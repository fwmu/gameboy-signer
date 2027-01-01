import Counts
import Reader

/-! `fits` says whether a proposal is a plain payment: SOL from one address to another, and nothing else.
The signer puts "SEND" and the amount on the screen only if it says yes. -/

open Cpu

def Cpu.de (s : Cpu) : Word := s.d ++ s.e

/-- What an address holds, when the memory is m. -/
def look (m : Word → Byte) (p : Word) : Byte := if p.ult 0x8000#16 then romAt p else m p

/-- The n bytes at p look like the form at t: two bytes for each, 0 and the byte that has to be there, or something else for any. -/
def Like (m : Word → Byte) : Nat → Word → Word → Bool
  | 0, _, _ => true
  | n + 1, t, p => (look m t != 0 || look m (t + 1) == look m p) && Like m n (t + 2) (p + 1)

theorem fetchedF : fetch 0x3618#16 = some .ldADe ∧ fetch 0x3619#16 = some (.incP .de) ∧ fetch 0x361A#16 = some (.or_ .a)
    ∧ fetch 0x361B#16 = some (.jrIf .nz 7#8) ∧ fetch 0x361D#16 = some .ldADe ∧ fetch 0x361E#16 = some (.ld .c .a)
    ∧ fetch 0x361F#16 = some .ldHlInc ∧ fetch 0x3620#16 = some (.cp .c) ∧ fetch 0x3621#16 = some (.retIf .nz)
    ∧ fetch 0x3622#16 = some (.jr 1#8) ∧ fetch 0x3624#16 = some .ldHlInc ∧ fetch 0x3625#16 = some (.incP .de)
    ∧ fetch 0x3626#16 = some (.dec .b) ∧ fetch 0x3627#16 = some (.jrIf .nz 0xEF#8) ∧ fetch 0x3629#16 = some .ret := by decide +kernel

attribute [local irreducible] fetch

theorem high_low (w : Word) : highOf w ++ lowOf w = w := by unfold highOf lowOf; bv_decide
theorem split_join (w : Word) : w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w := by bv_decide

macro "fi" i:term : tactic => `(tactic|
  (refine Ends.step $i (by simp only [fetchedF]) ?_
   simp only [exec, size, Cpu.set, Cpu.get, Cpu.setPair, Cpu.getPair, Cpu.minus, Cpu.test, Cpu.hl, high_low, split_join,
     BitVec.reduceAdd, BitVec.reduceSignExtend]))

/-- One byte: either it's wrong and we are back at the caller with nz, or we are one byte further. -/
def Turn (s t : Cpu) : Prop :=
  t.ram = s.ram ∧
  if look s.ram s.de != 0 || look s.ram (s.de + 1) == look s.ram s.hl then
    t.pc = 0x3627#16 ∧ t.sp = s.sp ∧ t.b = s.b - 1 ∧ t.fz = (s.b - 1 == 0) ∧ t.de = s.de + 2 ∧ t.hl = s.hl + 1
  else t.pc = s.top ∧ t.sp = s.sp + 2 ∧ t.fz = false

theorem two (w : Word) : w + 1 + 1 = w + 2 := by rw [BitVec.add_assoc]; rfl

theorem self_or (x : Byte) : (x ||| x == 0) = (x == 0) := by rw [BitVec.or_self]

theorem equal_minus (x y : Byte) : (x - y - BitVec.zeroExtend 8 (BitVec.ofBool false) == 0) = (y == x) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor <;> intro h
  · bv_decide
  · bv_decide

theorem turn {s : Cpu} (p : s.pc = 0x3618#16) : Ends (Turn s) s := by
  obtain ⟨a, b, c, d, e, h, l, fz, fn, fh, fc, sp, pc, ram⟩ := s
  simp only at p
  subst p
  have r : ∀ (s : Cpu) (q : Word), s.ram = ram → s.read q = look ram q := fun s q k => by simp only [Cpu.read, look, k]
  fi .ldADe
  rw [r _ _ rfl]
  fi (.incP .de)
  fi (.or_ .a)
  fi (.jrIf .nz 7#8)
  simp only [self_or]
  cases k : (look ram (d ++ e) == 0)
  case false =>
    have yes : (look ram (d ++ e) != 0) = true := by simp only [bne, k, Bool.not_false]
    simp only [Bool.not_false, if_true]
    fi .ldHlInc
    fi (.incP .de)
    fi (.dec .b)
    refine Ends.now ⟨rfl, ?_⟩
    simp only [yes, Bool.true_or, if_true, Cpu.hl, Cpu.de, high_low, split_join, two]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  have no : (look ram (d ++ e) != 0) = false := by simp only [bne, k, Bool.not_true]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  fi .ldADe
  rw [r _ _ rfl]
  fi (.ld .c .a)
  fi .ldHlInc
  rw [r _ _ rfl]
  fi (.cp .c)
  fi (.retIf .nz)
  simp only [equal_minus]
  cases q : (look ram ((d ++ e : Word) + 1) == look ram (h ++ l))
  case false =>
    simp only [Bool.not_false, if_true]
    refine Ends.now ⟨rfl, ?_⟩
    simp only [no, q, Cpu.hl, Cpu.de, Bool.or_self, Bool.false_eq_true, if_false]
    exact ⟨rfl, trivial, trivial⟩
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  fi (.jr 1#8)
  fi (.incP .de)
  fi (.dec .b)
  refine Ends.now ⟨rfl, ?_⟩
  simp only [no, q, Cpu.hl, Cpu.de, Bool.false_or, if_true, high_low, split_join, two]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Back at the caller, with z if all n bytes are as they should be. Nothing in memory was changed. -/
def Tells (s : Cpu) (n : Nat) (t : Cpu) : Prop :=
  t.pc = s.top ∧ t.sp = s.sp + 2 ∧ t.ram = s.ram ∧ t.fz = Like s.ram n s.de s.hl

theorem top_same {s t : Cpu} (sp : t.sp = s.sp) (ram : t.ram = s.ram) : t.top = s.top := by
  simp only [Cpu.top, Cpu.read, sp, ram]

theorem fits_tells : ∀ (n : Nat) (s : Cpu), s.pc = 0x3618#16 → s.b.toNat = n + 1 → Ends (Tells s (n + 1)) s := by
  intro n
  induction n with
  | zero =>
    intro s p hb
    refine (turn p).then fun t ⟨tr, h⟩ => ?_
    split at h
    case isFalse q =>
      obtain ⟨tpc, tsp, tz⟩ := h
      refine Ends.now ⟨tpc, tsp, tr, ?_⟩
      simp only [Like, Bool.eq_false_iff.mpr q, Bool.false_and, tz]
    case isTrue q =>
      obtain ⟨tpc, tsp, tb, tz, td, th⟩ := h
      have one : s.b - 1 = 0 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, hb]; rfl
      have z : t.fz = true := by rw [tz, one]; rfl
      refine Ends.step (.jrIf .nz 0xEF#8) (by rw [tpc]; simp only [fetchedF]) ?_
      refine Ends.step .ret (by simp only [exec, size, Cpu.test, z, tpc, Bool.not_true, Bool.false_eq_true, if_false, BitVec.reduceAdd, fetchedF]) ?_
      refine Ends.now ⟨?_, ?_, ?_, ?_⟩
      · exact top_same (s := s) tsp tr
      · exact congrArg (· + 2) tsp
      · exact tr
      · simp only [Like, q, Bool.and_self]; exact z
  | succ n ih =>
    intro s p hb
    refine (turn p).then fun t ⟨tr, h⟩ => ?_
    split at h
    case isFalse q =>
      obtain ⟨tpc, tsp, tz⟩ := h
      refine Ends.now ⟨tpc, tsp, tr, ?_⟩
      rw [Like, Bool.eq_false_iff.mpr q, Bool.false_and, tz]
    case isTrue q =>
      obtain ⟨tpc, tsp, tb, tz, td, th⟩ := h
      have lt := s.b.isLt
      have less : (s.b - 1).toNat = n + 1 := by
        rw [BitVec.toNat_sub, hb]
        show (2 ^ 8 - 1 + (n + 1 + 1)) % 2 ^ 8 = n + 1
        omega
      have nz : t.fz = false := by
        rw [tz]
        apply Bool.eq_false_iff.mpr
        intro e
        have := congrArg BitVec.toNat (eq_of_beq e)
        rw [less] at this
        exact absurd this (by simp)
      refine Ends.step (.jrIf .nz 0xEF#8) (by rw [tpc]; simp only [fetchedF]) ?_
      refine (ih (exec { t with pc := t.pc + size (.jrIf .nz 0xEF#8) } (.jrIf .nz 0xEF#8)) ?_ ?_).then fun u r => Ends.now ?_
      · simp only [exec, size, Cpu.test, nz, tpc, Bool.not_false, if_true, BitVec.reduceAdd, BitVec.reduceSignExtend]
      · show t.b.toNat = n + 1
        rw [tb, less]
      · obtain ⟨upc, usp, ur, uz⟩ := r
        refine ⟨upc.trans (top_same tsp tr), ?_, ur.trans tr, ?_⟩
        · rw [usp]; exact congrArg (· + 2) tsp
        · rw [uz]
          show Like t.ram (n + 1) t.de t.hl = Like s.ram (n + 1 + 1) s.de s.hl
          rw [tr, td, th]
          conv => rhs; rw [Like, q, Bool.true_and]

theorem far (p : Word) (k i : Nat) : p + BitVec.ofNat 16 k + BitVec.ofNat 16 i = p + BitVec.ofNat 16 (k + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem like_iff (m : Word → Byte) : ∀ (n : Nat) (t p : Word), Like m n t p = true ↔
    ∀ i < n, look m (t + BitVec.ofNat 16 (2 * i)) ≠ 0 ∨ look m (t + BitVec.ofNat 16 (2 * i + 1)) = look m (p + BitVec.ofNat 16 i) := by
  intro n
  induction n with
  | zero => intro t p; simp [Like]
  | succ n ih =>
    intro t p
    rw [Like, Bool.and_eq_true, ih]
    have e2 : t + 2 = t + BitVec.ofNat 16 2 := rfl
    have e1 : p + 1 = p + BitVec.ofNat 16 1 := rfl
    have first : (look m t != 0 || look m (t + 1) == look m p) = true ↔
        (look m (t + BitVec.ofNat 16 (2 * 0)) ≠ 0 ∨ look m (t + BitVec.ofNat 16 (2 * 0 + 1)) = look m (p + BitVec.ofNat 16 0)) := by
      have z : ∀ q : Word, q + BitVec.ofNat 16 0 = q := fun q => BitVec.add_zero q
      have o : t + BitVec.ofNat 16 (2 * 0 + 1) = t + 1 := rfl
      rw [Nat.mul_zero, z, z, o]
      simp
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => exact first.mp h0
      | succ j =>
        have := h j (by omega)
        rw [e2, e1, far, far, far] at this
        rw [show 2 * (j + 1) = 2 + 2 * j by omega, show 2 + 2 * j + 1 = 2 + (2 * j + 1) by omega, show j + 1 = 1 + j by omega]
        exact this
    · intro h
      refine ⟨first.mpr (h 0 (by omega)), fun j hj => ?_⟩
      have := h (j + 1) (by omega)
      rw [show 2 * (j + 1) = 2 + 2 * j by omega, show 2 + 2 * j + 1 = 2 + (2 * j + 1) by omega, show j + 1 = 1 + j by omega] at this
      rw [e2, e1, far, far, far]
      exact this

/-- The form in the ROM is `sendForm`. -/
theorem form_there : ∀ i < 221, (sendformAt + BitVec.ofNat 16 (2 * i)).ult 0x8000#16 = true ∧ (sendformAt + BitVec.ofNat 16 (2 * i + 1)).ult 0x8000#16 = true
    ∧ romAt (sendformAt + BitVec.ofNat 16 (2 * i)) = (match Reader.sendForm[i]! with | none => 1 | some _ => 0)
    ∧ (Reader.sendForm[i]!).all (fun v => romAt (sendformAt + BitVec.ofNat 16 (2 * i + 1)) == v) = true := by native_decide

/-- One place of the form: 0 and a byte asks for that byte, and 1 for nothing. -/
theorem place (f : Option Byte) (x y z : Byte) (k : x = (match f with | none => 1 | some _ => 0)) (w : f.all (fun v => y == v) = true) :
    (x ≠ 0 ∨ y = z) ↔ ∀ v, f = some v → z = v := by
  subst k
  cases f with
  | none => simp
  | some v =>
    have e : y = v := eq_of_beq w
    subst e
    simp only [ne_eq, not_true_eq_false, false_or, Option.some.injEq, forall_eq']
    exact eq_comm

theorem form_long : Reader.sendForm.length = 221 := by decide +kernel

/-- What `fits` compares with the form in the ROM is what `Reader.sendForm` says. -/
theorem like_form (m : Word → Byte) (p : Word) : Like m 221 sendformAt p = true ↔
    ∀ i < 221, ∀ v, Reader.sendForm[i]! = some v → look m (p + BitVec.ofNat 16 i) = v := by
  rw [like_iff]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  obtain ⟨u0, u1, k, w⟩ := form_there i hi
  rw [show look m (sendformAt + BitVec.ofNat 16 (2 * i)) = romAt (sendformAt + BitVec.ofNat 16 (2 * i)) from if_pos u0,
    show look m (sendformAt + BitVec.ofNat 16 (2 * i + 1)) = romAt (sendformAt + BitVec.ofNat 16 (2 * i + 1)) from if_pos u1]
  exact place _ _ _ _ k w

/-- **The signer's question and its answer.** Called with the form and 221, `fits` comes back with z exactly when every byte at hl that the form
fixes is the byte that it says. `Reader.sendForm` is the form, and it is short enough to read. -/
theorem fits_is_a_payment {s : Cpu} (p : s.pc = fitsAt) (hb : s.b = 221) (hd : s.de = sendformAt) :
    Ends (fun t => t.pc = s.top ∧ t.sp = s.sp + 2 ∧ t.ram = s.ram
      ∧ (t.fz = true ↔ ∀ i < 221, ∀ v, Reader.sendForm[i]! = some v → look s.ram (s.hl + BitVec.ofNat 16 i) = v)) s := by
  have long : s.b.toNat = 220 + 1 := by rw [hb]; rfl
  refine (fits_tells 220 s p long).then fun t ⟨tpc, tsp, tr, tz⟩ => Ends.now ⟨tpc, tsp, tr, ?_⟩
  rw [tz, hd]
  exact like_form s.ram s.hl

#print axioms fits_is_a_payment
