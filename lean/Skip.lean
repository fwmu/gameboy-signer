import Cpu
import Std.Tactic.BVDecide

/-! `skip` moves hl past bc bytes of the message, if that many are left. Every length in a transaction goes through it.
The first version of it had no `jr c`, and a length near 65,535 went round the end of memory and passed. -/

def skip : List Instr := [.addHlBc, .jrC 7, .ldhA 0x80, .subL, .ldhA 0x81, .sbcH, .retNc]
def skipBytes : List (BitVec 8) := skip.flatMap encode

/-- The bytes of `skip` are in memory from p on. -/
def Loaded (mem : BitVec 16 → BitVec 8) (p : BitVec 16) : Prop :=
  ∀ i : Fin 10, mem (p + BitVec.ofNat 16 i) = skipBytes[i]!

theorem compares (x e : BitVec 16) : borrows (hi e) (hi x) (borrows (lo e) (lo x) false) = e.ult x := by
  unfold borrows hi lo
  bv_decide

theorem joined (x : BitVec 16) : hi x ++ lo x = x := by
  unfold hi lo
  bv_decide

theorem carries_iff (x y : BitVec 16) : carries x y = true ↔ 65536 ≤ x.toNat + y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  simp [carries, BitVec.msb_eq_decide, BitVec.toNat_add]
  omega

/-- What a message's end looks like in memory. -/
structure Ready (s : Cpu) (e : BitVec 16) : Prop where
  code : Loaded s.mem s.pc
  low : s.mem 0xFF80#16 = lo e
  high : s.mem 0xFF81#16 = hi e

theorem two {s : Cpu} {e : BitVec 16} (r : Ready s e) :
    run 2 s = { s with h := hi (s.hl + s.bc), l := lo (s.hl + s.bc), carry := carries s.hl s.bc,
                       pc := if carries s.hl s.bc then s.pc + 10#16 else s.pc + 3#16 } := by
  have c0 := r.code 0
  have c1 := r.code 1
  have c2 := r.code 2
  simp [skipBytes, skip, encode] at c0 c1 c2
  simp [run, step, decode, exec, c0, c1, c2, BitVec.add_assoc]

theorem step_of {s : Cpu} {i : Instr} (h : decode (s.mem s.pc) (s.mem (s.pc + 1#16)) = some i) : step s = exec s i := by
  simp only [step, h]

theorem parts (h l : BitVec 8) : hi (h ++ l) = h ∧ lo (h ++ l) = l := by
  unfold hi lo
  constructor <;> bv_decide

/-- The rest of `skip`, from any state: it compares hl with the end, and returns if hl isn't past it. -/
theorem tail {t : Cpu} {e : BitVec 16}
    (c3 : t.mem t.pc = 0xF0#8) (c4 : t.mem (t.pc + 1#16) = 0x80#8) (c5 : t.mem (t.pc + 2#16) = 0x95#8)
    (c6 : t.mem (t.pc + 3#16) = 0xF0#8) (c7 : t.mem (t.pc + 4#16) = 0x81#8) (c8 : t.mem (t.pc + 5#16) = 0x9C#8)
    (c9 : t.mem (t.pc + 6#16) = 0xD0#8) (low : t.mem 0xFF80#16 = lo e) (high : t.mem 0xFF81#16 = hi e) :
    (run 5 t).pc = (if e.ult t.hl then t.pc + 7#16 else t.back)
      ∧ (run 5 t).sp = (if e.ult t.hl then t.sp else t.sp + 2#16)
      ∧ (run 5 t).hl = t.hl ∧ (run 5 t).b = t.b ∧ (run 5 t).c = t.c ∧ (run 5 t).mem = t.mem := by
  have e1 : step t = exec t (.ldhA 0x80#8) := step_of (by simp [decode, c3, c4])
  generalize h1 : exec t (.ldhA 0x80#8) = t1 at e1
  have p1 : t1 = { t with a := t.mem 0xFF80#16, pc := t.pc + 2#16 } := by rw [← h1]; rfl
  have e2 : step t1 = exec t1 .subL := step_of (by simp [p1, decode, c5])
  generalize h2 : exec t1 .subL = t2 at e2
  have p2 : t2 = { t with a := lo e - t.l, carry := borrows (lo e) t.l false, pc := t.pc + 3#16 } := by
    rw [← h2, p1]; simp [exec, low, BitVec.add_assoc]
  have e3 : step t2 = exec t2 (.ldhA 0x81#8) := step_of (by simp [p2, decode, c6, c7, BitVec.add_assoc])
  generalize h3 : exec t2 (.ldhA 0x81#8) = t3 at e3
  have p3 : t3 = { t with a := hi e, carry := borrows (lo e) t.l false, pc := t.pc + 5#16 } := by
    rw [← h3, p2, ← high]; simp [exec, BitVec.add_assoc]
  have e4 : step t3 = exec t3 .sbcH := step_of (by simp [p3, decode, c8])
  generalize h4 : exec t3 .sbcH = t4 at e4
  have k : borrows (hi e) t.h (borrows (lo e) t.l false) = e.ult t.hl := by
    have q := compares t.hl e
    rw [show hi t.hl = t.h from (parts t.h t.l).1, show lo t.hl = t.l from (parts t.h t.l).2] at q
    exact q
  have p4 : ∃ a, t4 = { t with a := a, carry := e.ult t.hl, pc := t.pc + 6#16 } := by
    refine ⟨hi e - t.h - (BitVec.ofBool (borrows (lo e) t.l false)).zeroExtend 8, ?_⟩
    rw [← h4, p3, ← k]
    simp [exec, BitVec.add_assoc]
  obtain ⟨a, p4⟩ := p4
  have e5 : step t4 = exec t4 .retNc := step_of (by simp [p4, decode, c9])
  have all : run 5 t = exec t4 .retNc := by
    show step (step (step (step (step t)))) = _
    rw [e1, e2, e3, e4, e5]
  rw [all, p4]
  cases e.ult t.hl <;> simp [exec, Cpu.back, Cpu.hl, BitVec.add_assoc]

theorem five {s : Cpu} {e : BitVec 16} (r : Ready s e) (n : carries s.hl s.bc = false) :
    (run 7 s).pc = (if e.ult (s.hl + s.bc) then s.pc + 10#16 else s.back)
      ∧ (run 7 s).sp = (if e.ult (s.hl + s.bc) then s.sp else s.sp + 2#16)
      ∧ (run 7 s).hl = s.hl + s.bc ∧ (run 7 s).b = s.b ∧ (run 7 s).c = s.c ∧ (run 7 s).mem = s.mem := by
  have c3 : s.mem (s.pc + 3#16) = 0xF0#8 := r.code 3
  have c4 : s.mem (s.pc + 4#16) = 0x80#8 := r.code 4
  have c5 : s.mem (s.pc + 5#16) = 0x95#8 := r.code 5
  have c6 : s.mem (s.pc + 6#16) = 0xF0#8 := r.code 6
  have c7 : s.mem (s.pc + 7#16) = 0x81#8 := r.code 7
  have c8 : s.mem (s.pc + 8#16) = 0x9C#8 := r.code 8
  have c9 : s.mem (s.pc + 9#16) = 0xD0#8 := r.code 9
  have t : run 7 s = run 5 (run 2 s) := rfl
  have q := two r
  generalize run 2 s = u at t q
  have mem : u.mem = s.mem := by rw [q]
  have pc : u.pc = s.pc + 3#16 := by rw [q]; simp [n]
  have hl : u.hl = s.hl + s.bc := by rw [q]; exact joined _
  have sp : u.sp = s.sp := by rw [q]
  have b : u.b = s.b := by rw [q]
  have c : u.c = s.c := by rw [q]
  have back : u.back = s.back := by simp only [Cpu.back, mem, sp]
  have z := tail (t := u) (e := e) (by rw [mem, pc]; exact c3) (by simp [mem, pc, BitVec.add_assoc, c4])
    (by simp [mem, pc, BitVec.add_assoc, c5]) (by simp [mem, pc, BitVec.add_assoc, c6]) (by simp [mem, pc, BitVec.add_assoc, c7])
    (by simp [mem, pc, BitVec.add_assoc, c8]) (by simp [mem, pc, BitVec.add_assoc, c9]) (by rw [mem]; exact r.low) (by rw [mem]; exact r.high)
  rw [t]
  simpa [mem, pc, hl, sp, b, c, back, BitVec.add_assoc] using z

/-- **If the bytes are there, it returns, and hl is past them.** Nothing else that the caller needs has changed. -/
theorem skip_takes {s : Cpu} {e : BitVec 16} (r : Ready s e) (fits : s.hl.toNat + s.bc.toNat ≤ e.toNat) :
    ∃ n, (run n s).pc = s.back ∧ (run n s).hl.toNat = s.hl.toNat + s.bc.toNat ∧ (run n s).sp = s.sp + 2#16
      ∧ (run n s).b = s.b ∧ (run n s).c = s.c ∧ (run n s).mem = s.mem := by
  have he := e.isLt
  have n : carries s.hl s.bc = false := by
    rw [Bool.eq_false_iff, ne_eq, carries_iff]; omega
  have u : e.ult (s.hl + s.bc) = false := by
    simp [BitVec.ult, BitVec.toNat_add]; omega
  obtain ⟨pc, sp, hl, b, c, mem⟩ := five r n
  rw [u] at pc sp
  refine ⟨7, by simpa using pc, ?_, by simpa using sp, b, c, mem⟩
  rw [hl, BitVec.toNat_add]
  omega

/-- **If they aren't, it ends at the refusal that follows it**, for every hl and every length, also one that wraps. -/
theorem skip_refuses {s : Cpu} {e : BitVec 16} (r : Ready s e) (short : e.toNat < s.hl.toNat + s.bc.toNat) :
    ∃ n, (run n s).pc = s.pc + 10#16 ∧ (run n s).mem = s.mem := by
  by_cases n : carries s.hl s.bc
  · exact ⟨2, by rw [two r]; simp [n]⟩
  · have n : carries s.hl s.bc = false := by simpa using n
    have w : ¬ 65536 ≤ s.hl.toNat + s.bc.toNat := by rw [← carries_iff]; simp [n]
    have u : e.ult (s.hl + s.bc) = true := by
      simp [BitVec.ult, BitVec.toNat_add]; omega
    obtain ⟨pc, _, _, _, _, mem⟩ := five r n
    rw [u] at pc
    exact ⟨7, by simpa using pc, mem⟩

/-- The check that the first version made passes for this length, though it goes far past the end. -/
theorem first_version_was_wrong : ∃ hl bc e : BitVec 16, e.toNat < hl.toNat + bc.toNat ∧ e.ult (hl + bc) = false :=
  ⟨0xD200, 0xFF00, 0xD300, by decide, by decide⟩

#print axioms skip_takes
#print axioms skip_refuses
