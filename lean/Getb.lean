import Sm83
import Std.Tactic.BVDecide
open Cpu

/-! `getb` reads the next byte of the message, or refuses it if there is none. -/

/-- Where things are while a message is read: it lies in $D000 to $DFFF, and the stack below it. -/
structure Fits (s : Cpu) (e : Word) : Prop where
  low : s.ram 0xFF80#16 = e.extractLsb' 0 8
  high : s.ram 0xFF81#16 = e.extractLsb' 8 8
  from_ : (0xD000#16).ule s.hl
  upto : s.hl.ule e
  end_ : e.ult 0xE000#16
  above : (0xC100#16).ult s.sp
  below : s.sp.ule 0xD000#16

/-- As much of it as `getb` itself needs. -/
structure FitsLow (s : Cpu) (e : Word) : Prop where
  low : s.ram 0xFF80#16 = e.extractLsb' 0 8
  high : s.ram 0xFF81#16 = e.extractLsb' 8 8
  from_ : (0xD000#16).ule s.hl

/-- Going to `fail` with `why` in b. -/
def Refuses (why : Byte) (t : Cpu) : Prop := t.pc = failAt ∧ t.b = why


theorem fetched : fetch 0x340C#16 = some (.ldhA 0x80#8) ∧ fetch 0x340E#16 = some (.cp .l) ∧ fetch 0x340F#16 = some (.jrIf .nz 9#8)
    ∧ fetch 0x3411#16 = some (.ldhA 0x81#8) ∧ fetch 0x3413#16 = some (.cp .h) ∧ fetch 0x3414#16 = some (.jrIf .nz 4#8)
    ∧ fetch 0x3416#16 = some (.ldN .b 1#8) ∧ fetch 0x3418#16 = some (.jr 0xE6#8) ∧ fetch 0x341A#16 = some .ldHlInc
    ∧ fetch 0x341B#16 = some .ret := by decide

attribute [local irreducible] fetch

/-- One instruction, with its result worked out as far as it goes. -/
macro "go" i:term : tactic => `(tactic|
  (refine Ends.step $i (by simp only [fetched]) ?_
   simp only [exec, size, Cpu.set, Cpu.get, Cpu.minus, Cpu.shifted, Cpu.test, BitVec.reduceAdd, BitVec.reduceSignExtend]))

theorem same (x y : Byte) : (x - y - (BitVec.ofBool false).zeroExtend 8 == 0) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  bv_decide

theorem ends_with (h l : Byte) : (h ++ l).extractLsb' 0 8 = l ∧ (h ++ l).extractLsb' 8 8 = h := by
  constructor <;> bv_decide

theorem getb_end {s : Cpu} {e : Word} (f : FitsLow s e) (p : s.pc = 0x340C#16) (none_ : s.hl = e) : Ends (Refuses 1) s := by
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := s
  obtain ⟨low, high, -⟩ := f
  simp only [Cpu.hl] at p none_ low high
  subst p none_
  rw [(ends_with h l).1] at low
  rw [(ends_with h l).2] at high
  have r1 : ∀ s : Cpu, s.ram = ram → s.read (0xFF#8 ++ 0x80#8) = l := fun s q => by simp [Cpu.read, q, low]
  have r2 : ∀ s : Cpu, s.ram = ram → s.read (0xFF#8 ++ 0x81#8) = h := fun s q => by simp [Cpu.read, q, high]
  go (.ldhA 0x80#8)
  rw [r1 _ rfl]
  go (.cp .l)
  go (.jrIf .nz 9#8)
  simp only [same, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false]
  go (.ldhA 0x81#8)
  rw [r2 _ rfl]
  go (.cp .h)
  go (.jrIf .nz 4#8)
  simp only [same, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false]
  go (.ldN .b 1#8)
  go (.jr 0xE6#8)
  exact Ends.now ⟨rfl, rfl⟩

/-- It took a byte and returned. -/
structure Took (s t : Cpu) : Prop where
  pc : t.pc = s.top
  sp : t.sp = s.sp + 2
  a : t.a = s.ram s.hl
  hl : t.hl = s.hl + 1
  b : t.b = s.b
  c : t.c = s.c
  de : t.d = s.d ∧ t.e = s.e
  ram : t.ram = s.ram

theorem getb_last {s : Cpu} (from_ : (0xD000#16).ule s.hl) (p : s.pc = 0x341A#16) : Ends (Took s) s := by
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := s
  simp only [Cpu.hl] at p from_
  subst p
  have q : (h ++ l).ult 0x8000#16 = false := by bv_decide
  go .ldHlInc
  go .ret
  refine Ends.now ⟨rfl, rfl, ?_, ?_, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
  · simp only [Cpu.read, Cpu.hl, q]; rfl
  · simp only [Cpu.hl]; bv_decide

theorem getb_some {s : Cpu} {e : Word} (f : FitsLow s e) (p : s.pc = 0x340C#16) (some_ : s.hl ≠ e) : Ends (Took s) s := by
  have from_ := f.from_
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := s
  obtain ⟨low, high, -⟩ := f
  simp only [Cpu.hl] at p some_ low high from_
  subst p
  have r1 : ∀ s : Cpu, s.ram = ram → s.read (0xFF#8 ++ 0x80#8) = e.extractLsb' 0 8 := fun s q => by simp [Cpu.read, q, low]
  have r2 : ∀ s : Cpu, s.ram = ram → s.read (0xFF#8 ++ 0x81#8) = e.extractLsb' 8 8 := fun s q => by simp [Cpu.read, q, high]
  go (.ldhA 0x80#8)
  rw [r1 _ rfl]
  go (.cp .l)
  go (.jrIf .nz 9#8)
  simp only [same]
  cases z1 : (e.extractLsb' 0 8 == l)
  · simp only [Bool.not_false, if_true]
    refine Ends.then (getb_last ?_ ?_) ?_
    · exact from_
    · rfl
    · intro t k
      exact Ends.now ⟨k.pc, k.sp, k.a, k.hl, k.b, k.c, k.de, k.ram⟩
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  go (.ldhA 0x81#8)
  rw [r2 _ rfl]
  go (.cp .h)
  go (.jrIf .nz 4#8)
  simp only [same]
  have z2 : (e.extractLsb' 8 8 == h) = false := by
    rw [beq_eq_false_iff_ne]
    intro q
    have z1 := eq_of_beq z1
    apply some_
    bv_decide
  simp only [z2, Bool.not_false, if_true]
  refine Ends.then (getb_last ?_ ?_) ?_
  · exact from_
  · rfl
  · intro t k
    exact Ends.now ⟨k.pc, k.sp, k.a, k.hl, k.b, k.c, k.de, k.ram⟩

#print axioms getb_end
#print axioms getb_some
