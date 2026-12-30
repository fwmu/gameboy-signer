import Cpu
import Std.Tactic.BVDecide

/-! `skip` moves hl past bc bytes of the message, if that many are left. Every length in a transaction goes through it.
The first version of it had no `jr c`, and a length near 65,535 went round the end of memory and passed. -/

def skip : List Instr := [.addHlBc, .jrC 7, .ldhA 0x80, .subL, .ldhA 0x81, .sbcH, .retNc]
def skipBytes : List (BitVec 8) := skip.flatMap encode

/-- The bytes of `skip` are in memory from p on. -/
def Loaded (mem : BitVec 16 → BitVec 8) (p : BitVec 16) : Prop :=
  ∀ i : Fin 10, mem (p + BitVec.ofNat 16 i) = skipBytes[i]!

theorem compare (x e : BitVec 16) : borrows (hi e) (hi x) (borrows (lo e) (lo x) false) = e.ult x := by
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

theorem five {s : Cpu} {e : BitVec 16} (r : Ready s e) (n : carries s.hl s.bc = false) :
    let x := s.hl + s.bc
    run 7 s = if e.ult x then { run 7 s with pc := s.pc + 10#16, mem := s.mem }
      else { run 7 s with pc := s.back, sp := s.sp + 2#16, h := hi x, l := lo x, b := s.b, c := s.c, mem := s.mem } := by
  have c3 := r.code 3
  have c4 := r.code 4
  have c5 := r.code 5
  have c6 := r.code 6
  have c7 := r.code 7
  have c8 := r.code 8
  have c9 := r.code 9
  simp [skipBytes, skip, encode] at c3 c4 c5 c6 c7 c8 c9
  have t : run 7 s = run 5 (run 2 s) := rfl
  intro x
  rw [t, two r]
  simp [n, run, step, decode, exec, c3, c4, c5, c6, c7, c8, c9, BitVec.add_assoc, r.low, r.high, compare]
  by_cases u : e.ult x <;> simp [x, Cpu.back] at u ⊢ <;> simp [u]

/-- **If the bytes are there, it returns, and hl is past them.** Nothing else that the caller needs has changed. -/
theorem skip_takes {s : Cpu} {e : BitVec 16} (r : Ready s e) (fits : s.hl.toNat + s.bc.toNat ≤ e.toNat) :
    ∃ n, (run n s).pc = s.back ∧ (run n s).hl.toNat = s.hl.toNat + s.bc.toNat ∧ (run n s).sp = s.sp + 2#16
      ∧ (run n s).b = s.b ∧ (run n s).c = s.c ∧ (run n s).mem = s.mem := by
  have he := e.isLt
  have n : carries s.hl s.bc = false := by
    rw [Bool.eq_false_iff, ne_eq, carries_iff]; omega
  have u : e.ult (s.hl + s.bc) = false := by
    simp [BitVec.ult, BitVec.toNat_add]; omega
  refine ⟨7, ?_⟩
  have f := five r n
  simp only [u] at f
  rw [f]
  simp [Cpu.hl, joined]
  simp [Cpu.hl] at fits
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
    refine ⟨7, ?_⟩
    have f := five r n
    simp only [u] at f
    rw [f]
    simp

/-- The check that the first version made passes for this length, though it goes far past the end. -/
theorem first_version_was_wrong : ∃ hl bc e : BitVec 16, e.toNat < hl.toNat + bc.toNat ∧ e.ult (hl + bc) = false :=
  ⟨0xD200, 0xFF00, 0xD300, by decide, by decide⟩

#print axioms skip_takes
#print axioms skip_refuses
