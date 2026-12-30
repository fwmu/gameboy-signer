import Compact

/-! `skip` moves hl past bc bytes of the message, if that many are left. Every length in a transaction goes through it.
The first version of it had no `jr c`, and a length near 65,535 went round the end of memory and passed. -/

open Cpu

/-- hl + bc isn't past e, counted without going round at 65,536. -/
def Fit (p n e : Word) : Bool := (p.zeroExtend 17 + n.zeroExtend 17).ule (e.zeroExtend 17)

def Skips (s : Cpu) (e : Word) (t : Cpu) : Prop :=
  if Fit s.hl s.bc e then t.pc = s.top ∧ t.sp = s.sp + 2 ∧ t.hl = s.hl + s.bc ∧ t.b = s.b ∧ t.c = s.c ∧ t.d = s.d ∧ t.e = s.e ∧ t.ram = s.ram
  else Refuses 1 t

theorem fetchedS : fetch 0x341C#16 = some .addHlBc ∧ fetch 0x341D#16 = some (.jrIf .c 7#8) ∧ fetch 0x341F#16 = some (.ldhA 0x80#8)
    ∧ fetch 0x3421#16 = some (.sub .l) ∧ fetch 0x3422#16 = some (.ldhA 0x81#8) ∧ fetch 0x3424#16 = some (.sbc .h)
    ∧ fetch 0x3425#16 = some (.retIf .nc) ∧ fetch 0x3426#16 = some (.ldN .b 1#8) ∧ fetch 0x3428#16 = some (.jr 0xD6#8) := by decide

attribute [local irreducible] fetch

macro "sk" i:term : tactic => `(tactic|
  (refine Ends.step $i (by simp only [fetchedS]) ?_
   simp only [exec, size, Cpu.set, Cpu.get, Cpu.minus, Cpu.test, Cpu.hl, Cpu.bc, BitVec.reduceAdd, BitVec.reduceSignExtend]))

theorem short {s : Cpu} (p : s.pc = 0x3426#16) : Ends (Refuses 1) s := by
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := s
  simp only at p
  subst p
  sk (.ldN .b 1#8)
  sk (.jr 0xD6#8)
  exact Ends.now ⟨rfl, rfl⟩

theorem fit_round (p n e : Word) (k : (p.zeroExtend 17 + n.zeroExtend 17).msb = true) : Fit p n e = false := by
  unfold Fit; bv_decide

theorem fit_compared (p n e : Word) (k : (p.zeroExtend 17 + n.zeroExtend 17).msb = false) :
    (((e.extractLsb' 8 8).zeroExtend 9).ult (((p + n).extractLsb' 8 8).zeroExtend 9 + (BitVec.ofBool
      (((e.extractLsb' 0 8).zeroExtend 9).ult (((p + n).extractLsb' 0 8).zeroExtend 9 + (BitVec.ofBool false).zeroExtend 9))).zeroExtend 9))
    = !Fit p n e := by
  unfold Fit; bv_decide

theorem skip_reads {s : Cpu} {e : Word} (low : s.ram 0xFF80#16 = e.extractLsb' 0 8) (high : s.ram 0xFF81#16 = e.extractLsb' 8 8)
    (p : s.pc = 0x341C#16) : Ends (Skips s e) s := by
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := s
  simp only at p low high
  subst p
  have r1 : ∀ s : Cpu, s.ram = ram → s.read (0xFF#8 ++ 0x80#8) = e.extractLsb' 0 8 := fun s q => by simp [Cpu.read, q, low]
  have r2 : ∀ s : Cpu, s.ram = ram → s.read (0xFF#8 ++ 0x81#8) = e.extractLsb' 8 8 := fun s q => by simp [Cpu.read, q, high]
  sk .addHlBc
  sk (.jrIf .c 7#8)
  cases k : ((h ++ l : Word).zeroExtend 17 + (b ++ c : Word).zeroExtend 17).msb
  case true =>
    simp only [if_true]
    refine Ends.then (short ?_) ?_
    · rfl
    intro t r
    refine Ends.now ?_
    have q := fit_round _ _ e k
    simp only [Skips, Cpu.hl, Cpu.bc, q, Bool.false_eq_true, if_false]
    exact r
  simp only [Bool.false_eq_true, if_false]
  sk (.ldhA 0x80#8)
  rw [r1 _ rfl]
  sk (.sub .l)
  sk (.ldhA 0x81#8)
  rw [r2 _ rfl]
  sk (.sbc .h)
  sk (.retIf .nc)
  simp only [fit_compared _ _ e k, Bool.not_not]
  cases q : Fit (h ++ l) (b ++ c) e
  case true =>
    simp only [if_true]
    refine Ends.now ?_
    simp only [Skips, Cpu.hl, Cpu.bc, q, if_true]
    refine ⟨by trivial, by trivial, ?_, by trivial, by trivial, by trivial, by trivial, by trivial⟩
    bv_decide
  simp only [Bool.false_eq_true, if_false]
  refine Ends.then (short ?_) ?_
  · rfl
  intro t r
  refine Ends.now ?_
  simp only [Skips, Cpu.hl, Cpu.bc, q, Bool.false_eq_true, if_false]
  exact r

#print axioms skip_reads
