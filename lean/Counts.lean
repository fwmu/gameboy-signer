import Skips

/-! The two small routines: `count` adds up accounts and stays below 256, and `times32` is the size of all addresses. -/

open Cpu

theorem fetchedN : fetch 0x346E#16 = some (.add .c) ∧ fetch 0x346F#16 = some (.jrIf .c 7#8) ∧ fetch 0x3471#16 = some (.ld .e .a)
    ∧ fetch 0x3472#16 = some (.ld .a .b) ∧ fetch 0x3473#16 = some (.or_ .a) ∧ fetch 0x3474#16 = some (.jrIf .nz 2#8)
    ∧ fetch 0x3476#16 = some (.ld .a .e) ∧ fetch 0x3477#16 = some .ret ∧ fetch 0x3478#16 = some (.ldN .b 7#8)
    ∧ fetch 0x347A#16 = some (.jp 0x3400#16) := by decide

theorem fetchedT : fetch 0x345C#16 = some (.ldAAt 0xC008#16) ∧ fetch 0x345F#16 = some (.swap .a) ∧ fetch 0x3461#16 = some (.ld .c .a)
    ∧ fetch 0x3462#16 = some (.andN 0x0F#8) ∧ fetch 0x3464#16 = some (.ld .b .a) ∧ fetch 0x3465#16 = some (.ld .a .c)
    ∧ fetch 0x3466#16 = some (.andN 0xF0#8) ∧ fetch 0x3468#16 = some (.ld .c .a) ∧ fetch 0x3469#16 = some (.sla .c)
    ∧ fetch 0x346B#16 = some (.rl .b) ∧ fetch 0x346D#16 = some .ret := by decide

attribute [local irreducible] fetch

macro "co" i:term : tactic => `(tactic|
  (refine Ends.step $i (by simp only [fetchedN, fetchedT]) ?_
   simp only [exec, size, Cpu.set, Cpu.get, Cpu.plus, Cpu.shifted, Cpu.test, BitVec.reduceAdd, BitVec.reduceSignExtend]))

/-- a + n is below 256, counted without going round. -/
def Below (a : Byte) (n : Word) : Bool := (a.zeroExtend 17 + n.zeroExtend 17).ult 256#17

def Counts (s t : Cpu) : Prop :=
  if Below s.a s.bc then t.pc = s.top ∧ t.sp = s.sp + 2 ∧ t.a = s.a + s.c ∧ t.d = s.d ∧ t.hl = s.hl ∧ t.b = s.b ∧ t.c = s.c ∧ t.ram = s.ram
  else Refuses 7 t

theorem too_many {s : Cpu} (p : s.pc = 0x3478#16) : Ends (Refuses 7) s := by
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := s
  simp only at p
  subst p
  co (.ldN .b 7#8)
  co (.jp 0x3400#16)
  exact Ends.now ⟨rfl, rfl⟩

theorem below_carry (a b c : Byte) (k : (a.zeroExtend 9 + c.zeroExtend 9 + (BitVec.ofBool false).zeroExtend 9).msb = true) :
    Below a (b ++ c) = false := by unfold Below; bv_decide
theorem below_high (a b c : Byte) (k : (b ||| b == 0) = false) : Below a (b ++ c) = false := by
  have n : b ≠ 0#8 := fun z => by subst z; simp at k
  clear k
  unfold Below; bv_decide
theorem below_ok (a b c : Byte) (k : (a.zeroExtend 9 + c.zeroExtend 9 + (BitVec.ofBool false).zeroExtend 9).msb = false)
    (z : (b ||| b == 0) = true) : Below a (b ++ c) = true := by
  have n : b = 0#8 := by have q := eq_of_beq z; rwa [BitVec.or_self] at q
  clear z
  unfold Below; bv_decide

theorem count_adds {s : Cpu} (p : s.pc = 0x346E#16) : Ends (Counts s) s := by
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := s
  simp only at p
  subst p
  co (.add .c)
  co (.jrIf .c 7#8)
  cases k : (a.zeroExtend 9 + c.zeroExtend 9 + (BitVec.ofBool false).zeroExtend 9).msb
  case true =>
    simp only [if_true]
    refine Ends.then (too_many (by rfl)) fun t r => Ends.now ?_
    simp only [Counts, Cpu.bc, below_carry a b c k, Bool.false_eq_true, if_false]
    exact r
  simp only [Bool.false_eq_true, if_false]
  co (.ld .e .a)
  co (.ld .a .b)
  co (.or_ .a)
  co (.jrIf .nz 2#8)
  cases z : (b ||| b == 0)
  case false =>
    simp only [Bool.not_false, if_true]
    refine Ends.then (too_many (by rfl)) fun t r => Ends.now ?_
    simp only [Counts, Cpu.bc, below_high a b c z, Bool.false_eq_true, if_false]
    exact r
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  co (.ld .a .e)
  co .ret
  refine Ends.now ?_
  simp only [Counts, Cpu.bc, below_ok a b c k z, if_true]
  refine ⟨by trivial, by trivial, ?_, by trivial, by trivial, by trivial, by trivial, by trivial⟩
  bv_decide

structure Sized (s t : Cpu) : Prop where
  pc : t.pc = s.top
  sp : t.sp = s.sp + 2
  bc : t.bc = (s.ram 0xC008#16).zeroExtend 16 <<< 5
  hl : t.hl = s.hl
  d : t.d = s.d
  ram : t.ram = s.ram

theorem times32_sizes {s : Cpu} (p : s.pc = 0x345C#16) : Ends (Sized s) s := by
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := s
  simp only at p
  subst p
  have r1 : ∀ s : Cpu, s.ram = ram → s.read 0xC008#16 = ram 0xC008#16 := fun s q => by simp [Cpu.read, q]
  co (.ldAAt 0xC008#16)
  rw [r1 _ rfl]
  co (.swap .a)
  co (.ld .c .a)
  co (.andN 0x0F#8)
  co (.ld .b .a)
  co (.ld .a .c)
  co (.andN 0xF0#8)
  co (.ld .c .a)
  co (.sla .c)
  co (.rl .b)
  co .ret
  refine Ends.now ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp only [Cpu.bc]
  generalize ram 0xC008#16 = n
  bv_decide

#print axioms count_adds
#print axioms times32_sizes
