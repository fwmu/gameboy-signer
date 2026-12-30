import Rom

/-! The Game Boy's CPU, the SM83, as far as the message reader uses it. It fetches the ROM's own bytes, and decodes them itself.

What it leaves out: time, interrupts, and that memory at $E000 is a copy of the memory at $C000. The proofs never touch that copy. -/

abbrev Byte := BitVec 8
abbrev Word := BitVec 16

structure Cpu where
  a : Byte
  b : Byte
  c : Byte
  d : Byte
  e : Byte
  h : Byte
  l : Byte
  /-- zero, subtract, half carry, carry -/
  fz : Bool
  fn : Bool
  fh : Bool
  fc : Bool
  sp : Word
  pc : Word
  ram : Word → Byte

/-- The byte of the ROM at p. Outside of the routines that Rom.lean has it is 0. -/
def romAt (p : Word) : Byte := romBytes.getD (p.toNat - romStart) 0

inductive Reg | b | c | d | e | h | l | a deriving DecidableEq
inductive Pair | bc | de | hl | af deriving DecidableEq
inductive Cond | nz | z | nc | c deriving DecidableEq

inductive Instr
  | nop
  | ld (to from_ : Reg)
  | ldN (to : Reg) (n : Byte)
  | ldHlInc
  | ldhA (n : Byte)
  | addHlBc
  | cp (r : Reg)
  | cpN (n : Byte)
  | sub (r : Reg)
  | sbc (r : Reg)
  | or_ (r : Reg)
  | andN (n : Byte)
  | bit7 (r : Reg)
  | res7 (r : Reg)
  | srl (r : Reg)
  | rrca
  | push (p : Pair)
  | pop (p : Pair)
  | jr (d : Byte)
  | jrIf (k : Cond) (d : Byte)
  | call (to : Word)
  | ret
  | retIf (k : Cond)
  deriving DecidableEq

def reg : BitVec 3 → Option Reg
  | 0 => some .b | 1 => some .c | 2 => some .d | 3 => some .e
  | 4 => some .h | 5 => some .l | 6 => none | 7 => some .a
def pair : BitVec 2 → Pair
  | 0 => .bc | 1 => .de | 2 => .hl | 3 => .af
def condition : BitVec 2 → Cond
  | 0 => .nz | 1 => .z | 2 => .nc | 3 => .c

/-- The instruction that starts with byte x, followed by y and w. `none` is one that the model doesn't have. -/
def decode (x y w : Byte) : Option Instr :=
  let low := x.extractLsb' 0 3
  let mid := x.extractLsb' 3 3
  let cc := x.extractLsb' 3 2
  let pp := x.extractLsb' 4 2
  if x == 0x00 then some .nop
  else if x == 0x09 then some .addHlBc
  else if x == 0x0F then some .rrca
  else if x == 0x18 then some (.jr y)
  else if x == 0x2A then some .ldHlInc
  else if x == 0xC9 then some .ret
  else if x == 0xCD then some (.call (w ++ y))
  else if x == 0xE6 then some (.andN y)
  else if x == 0xF0 then some (.ldhA y)
  else if x == 0xFE then some (.cpN y)
  else if x &&& 0xE7 == 0x20 then some (.jrIf (condition cc) y)
  else if x &&& 0xE7 == 0xC0 then some (.retIf (condition cc))
  else if x &&& 0xCF == 0xC5 then some (.push (pair pp))
  else if x &&& 0xCF == 0xC1 then some (.pop (pair pp))
  else if x &&& 0xC7 == 0x06 then (reg mid).map (.ldN · y)
  else if x &&& 0xC0 == 0x40 then (reg mid).bind fun t => (reg low).map (.ld t ·)
  else if x &&& 0xF8 == 0x90 then (reg low).map .sub
  else if x &&& 0xF8 == 0x98 then (reg low).map .sbc
  else if x &&& 0xF8 == 0xB0 then (reg low).map .or_
  else if x &&& 0xF8 == 0xB8 then (reg low).map .cp
  else if x == 0xCB then
    let r := reg (y.extractLsb' 0 3)
    if y &&& 0xF8 == 0x78 then r.map .bit7
    else if y &&& 0xF8 == 0xB8 then r.map .res7
    else if y &&& 0xF8 == 0x38 then r.map .srl
    else none
  else none

def fetch (p : Word) : Option Instr := decode (romAt p) (romAt (p + 1)) (romAt (p + 2))

namespace Cpu

def get (s : Cpu) : Reg → Byte
  | .b => s.b | .c => s.c | .d => s.d | .e => s.e | .h => s.h | .l => s.l | .a => s.a
def set (s : Cpu) (r : Reg) (v : Byte) : Cpu :=
  match r with
  | .b => { s with b := v } | .c => { s with c := v } | .d => { s with d := v } | .e => { s with e := v }
  | .h => { s with h := v } | .l => { s with l := v } | .a => { s with a := v }

def flags (s : Cpu) : Byte :=
  BitVec.ofBool s.fz ++ BitVec.ofBool s.fn ++ BitVec.ofBool s.fh ++ BitVec.ofBool s.fc ++ 0#4
def getPair (s : Cpu) : Pair → Word
  | .bc => s.b ++ s.c | .de => s.d ++ s.e | .hl => s.h ++ s.l | .af => s.a ++ s.flags
def setPair (s : Cpu) (p : Pair) (hi lo : Byte) : Cpu :=
  match p with
  | .bc => { s with b := hi, c := lo } | .de => { s with d := hi, e := lo } | .hl => { s with h := hi, l := lo }
  | .af => { s with a := hi, fz := lo.getLsbD 7, fn := lo.getLsbD 6, fh := lo.getLsbD 5, fc := lo.getLsbD 4 }

def hl (s : Cpu) : Word := s.h ++ s.l
def bc (s : Cpu) : Word := s.b ++ s.c

def test (s : Cpu) : Cond → Bool
  | .nz => !s.fz | .z => s.fz | .nc => !s.fc | .c => s.fc

/-- What an address holds. Below $8000 is the cartridge. -/
def read (s : Cpu) (p : Word) : Byte := if p.ult 0x8000#16 then romAt p else s.ram p
/-- Writing to the cartridge changes no memory. -/
def write (m : Word → Byte) (p : Word) (v : Byte) : Word → Byte :=
  fun q => if q == p && !p.ult 0x8000#16 then v else m q

/-- Puts v on the stack. -/
def pushed (s : Cpu) (v : Word) : Cpu :=
  { s with ram := write (write s.ram (s.sp - 1) (v.extractLsb' 8 8)) (s.sp - 2) (v.extractLsb' 0 8), sp := s.sp - 2 }
def top (s : Cpu) : Word := s.read (s.sp + 1) ++ s.read s.sp

/-- a - v - k, and the flags that it sets. -/
def minus (s : Cpu) (v : Byte) (k : Bool) : Cpu :=
  let k8 := (BitVec.ofBool k).zeroExtend 8
  let r := s.a - v - k8
  { s with
    a := r, fz := r == 0, fn := true
    fh := ((s.a &&& 15).ult ((v &&& 15) + k8))
    fc := (s.a.zeroExtend 9).ult (v.zeroExtend 9 + (BitVec.ofBool k).zeroExtend 9) }

end Cpu
open Cpu

/-- Does instruction i. s.pc is already past it. -/
def exec (s : Cpu) : Instr → Cpu
  | .nop => s
  | .ld t f => s.set t (s.get f)
  | .ldN t n => s.set t n
  | .ldHlInc => { s with a := s.read s.hl, h := (s.hl + 1).extractLsb' 8 8, l := (s.hl + 1).extractLsb' 0 8 }
  | .ldhA n => { s with a := s.read (0xFF#8 ++ n) }
  | .addHlBc =>
    let r := s.hl + s.bc
    { s with
      h := r.extractLsb' 8 8, l := r.extractLsb' 0 8, fn := false
      fh := (0xFFF#16).ult ((s.hl &&& 0xFFF) + (s.bc &&& 0xFFF))
      fc := (s.hl.zeroExtend 17 + s.bc.zeroExtend 17).msb }
  | .cp r => { s.minus (s.get r) false with a := s.a }
  | .cpN n => { s.minus n false with a := s.a }
  | .sub r => s.minus (s.get r) false
  | .sbc r => s.minus (s.get r) s.fc
  | .or_ r => { s with a := s.a ||| s.get r, fz := (s.a ||| s.get r) == 0, fn := false, fh := false, fc := false }
  | .andN n => { s with a := s.a &&& n, fz := (s.a &&& n) == 0, fn := false, fh := true, fc := false }
  | .bit7 r => { s with fz := !(s.get r).msb, fn := false, fh := true }
  | .res7 r => s.set r (s.get r &&& 0x7F)
  | .srl r => { s.set r (s.get r >>> 1) with fz := (s.get r >>> 1) == 0, fn := false, fh := false, fc := (s.get r).getLsbD 0 }
  | .rrca => { s with a := s.a.rotateRight 1, fz := false, fn := false, fh := false, fc := s.a.getLsbD 0 }
  | .push p => s.pushed (s.getPair p)
  | .pop p => { s.setPair p (s.read (s.sp + 1)) (s.read s.sp) with sp := s.sp + 2 }
  | .jr d => { s with pc := s.pc + d.signExtend 16 }
  | .jrIf k d => { s with pc := if s.test k then s.pc + d.signExtend 16 else s.pc }
  | .call t => { s.pushed s.pc with pc := t }
  | .ret => { s with pc := s.top, sp := s.sp + 2 }
  | .retIf k => { s with pc := if s.test k then s.top else s.pc, sp := if s.test k then s.sp + 2 else s.sp }

def size : Instr → Word
  | .ldN .. | .ldhA _ | .cpN _ | .andN _ | .bit7 _ | .res7 _ | .srl _ | .jr _ | .jrIf .. => 2
  | .call _ => 3
  | _ => 1

/-- One instruction. A byte that the model doesn't have stops it. -/
def step (s : Cpu) : Cpu :=
  match fetch s.pc with
  | some i => exec { s with pc := s.pc + size i } i
  | none => s

def run : Nat → Cpu → Cpu
  | 0, s => s
  | n + 1, s => run n (step s)

/-- From s, the CPU gets to a state where P holds. -/
def Ends (P : Cpu → Prop) (s : Cpu) : Prop := ∃ n, P (run n s)

theorem Ends.now {P : Cpu → Prop} {s : Cpu} (h : P s) : Ends P s := ⟨0, h⟩
theorem Ends.next {P : Cpu → Prop} {s : Cpu} (h : Ends P (step s)) : Ends P s :=
  let ⟨n, h⟩ := h; ⟨n + 1, h⟩
theorem Ends.step {P : Cpu → Prop} {s : Cpu} (i : Instr) (f : fetch s.pc = some i)
    (h : Ends P (exec { s with pc := s.pc + size i } i)) : Ends P s := by
  apply Ends.next
  have e : _root_.step s = exec { s with pc := s.pc + size i } i := by unfold _root_.step; rw [f]
  rw [e]
  exact h
theorem run_add (n m : Nat) (s : Cpu) : run (n + m) s = run m (run n s) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add]
    show run (n + m) (_root_.step s) = run m (run n (_root_.step s))
    exact ih _
theorem Ends.then {P Q : Cpu → Prop} {s : Cpu} (h : Ends Q s) (k : ∀ t, Q t → Ends P t) : Ends P s :=
  Exists.elim h fun n q => Exists.elim (k _ q) fun m p => ⟨n + m, (run_add n m s).symm ▸ p⟩
