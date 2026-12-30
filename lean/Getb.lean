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

/-- Going to `fail` with `why` in b. -/
def Refuses (why : Byte) (t : Cpu) : Prop := t.pc = failAt ∧ t.b = why

example : fetch getbAt = some (.ldhA 0x80) := by decide
example : fetch 0x13FB#16 = some (.jrIf .nz 9) := by decide

theorem fetched : fetch 0x13F8#16 = some (.ldhA 0x80) ∧ fetch 0x13FA#16 = some (.cp .l) ∧ fetch 0x13FB#16 = some (.jrIf .nz 9)
    ∧ fetch 0x13FD#16 = some (.ldhA 0x81) ∧ fetch 0x13FF#16 = some (.cp .h) ∧ fetch 0x1400#16 = some (.jrIf .nz 4)
    ∧ fetch 0x1402#16 = some (.ldN .b 1) ∧ fetch 0x1404#16 = some (.jr 0xE6) ∧ fetch 0x1406#16 = some .ldHlInc
    ∧ fetch 0x1407#16 = some .ret := by decide

/-- One instruction, with its result worked out as far as it goes. -/
macro "go" i:term : tactic => `(tactic|
  (refine Ends.step $i (by first | exact fetched.1 | simp only [fetched]) ?_
   simp only [exec, size, Cpu.set, Cpu.get, Cpu.minus, Cpu.test, Cpu.hl, Cpu.bc, BitVec.reduceAdd, BitVec.reduceSignExtend]))

theorem getb_end {s : Cpu} {e : Word} (f : Fits s e) (p : s.pc = getbAt) (none_ : s.hl = e) : Ends (Refuses 1) s := by
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := s
  obtain ⟨low, high, -, -, -, -, -⟩ := f
  simp only [Cpu.hl] at p none_ low high
  subst p none_
  have hl : (h ++ l).extractLsb' 0 8 = l := by bv_decide
  have hh : (h ++ l).extractLsb' 8 8 = h := by bv_decide
  rw [hl] at low
  rw [hh] at high
  go (.ldhA 0x80)
  go (.cp .l)
  go (.jrIf .nz 9)
  simp [Cpu.read, low]
  go (.ldhA 0x81)
  go (.cp .h)
  go (.jrIf .nz 4)
  simp [Cpu.read, high]
  go (.ldN .b 1)
  go (.jr 0xE6)
  exact Ends.now ⟨rfl, rfl⟩
