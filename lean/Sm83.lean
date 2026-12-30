import Bytes

/-! The Game Boy's CPU, the SM83, as far as the message reader uses it. It runs bytes, which it fetches and decodes itself.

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

/-- The byte of the ROM at p. Outside of the reader it is 0. -/
def romAt (p : Word) : Byte := romBytes.getD (p.toNat - base) 0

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
  | add (r : Reg)
  | adc (r : Reg)
  | xor_ (r : Reg)
  | subN (n : Byte)
  | sbcN (n : Byte)
  | dec (r : Reg)
  | incP (p : Pair)
  | decP (p : Pair)
  | ldP (p : Pair) (n : Word)
  | ldAAt (p : Word)
  | ldAtA (p : Word)
  | ldSpAt (p : Word)
  | ldSpHl
  | ldAtDe
  | ldADe
  | ldhTo (n : Byte)
  | swap (r : Reg)
  | sla (r : Reg)
  | rl (r : Reg)
  | scf
  | jp (to : Word)
  | jpIf (k : Cond) (to : Word)
  deriving DecidableEq

def regNo : Reg → Byte
  | .b => 0 | .c => 1 | .d => 2 | .e => 3 | .h => 4 | .l => 5 | .a => 7
def pairNo : Pair → Byte
  | .bc => 0 | .de => 1 | .hl => 2 | .af => 3
def condNo : Cond → Byte
  | .nz => 0 | .z => 1 | .nc => 2 | .c => 3
def lowOf (n : Word) : Byte := n.extractLsb' 0 8
def highOf (n : Word) : Byte := n.extractLsb' 8 8

/-- The bytes of an instruction. -/
def encode : Instr → List Byte
  | .nop => [0x00]
  | .ld t f => [0x40 + 8 * regNo t + regNo f]
  | .ldN t n => [0x06 + 8 * regNo t, n]
  | .ldHlInc => [0x2A]
  | .ldhA n => [0xF0, n]
  | .ldhTo n => [0xE0, n]
  | .addHlBc => [0x09]
  | .add r => [0x80 + regNo r]
  | .adc r => [0x88 + regNo r]
  | .sub r => [0x90 + regNo r]
  | .sbc r => [0x98 + regNo r]
  | .xor_ r => [0xA8 + regNo r]
  | .or_ r => [0xB0 + regNo r]
  | .cp r => [0xB8 + regNo r]
  | .subN n => [0xD6, n]
  | .sbcN n => [0xDE, n]
  | .andN n => [0xE6, n]
  | .cpN n => [0xFE, n]
  | .dec r => [0x05 + 8 * regNo r]
  | .incP p => [0x03 + 16 * pairNo p]
  | .decP p => [0x0B + 16 * pairNo p]
  | .ldP p n => [0x01 + 16 * pairNo p, lowOf n, highOf n]
  | .ldAAt p => [0xFA, lowOf p, highOf p]
  | .ldAtA p => [0xEA, lowOf p, highOf p]
  | .ldSpAt p => [0x08, lowOf p, highOf p]
  | .ldSpHl => [0xF9]
  | .ldAtDe => [0x12]
  | .ldADe => [0x1A]
  | .bit7 r => [0xCB, 0x78 + regNo r]
  | .res7 r => [0xCB, 0xB8 + regNo r]
  | .srl r => [0xCB, 0x38 + regNo r]
  | .swap r => [0xCB, 0x30 + regNo r]
  | .sla r => [0xCB, 0x20 + regNo r]
  | .rl r => [0xCB, 0x10 + regNo r]
  | .rrca => [0x0F]
  | .scf => [0x37]
  | .push p => [0xC5 + 16 * pairNo p]
  | .pop p => [0xC1 + 16 * pairNo p]
  | .jr d => [0x18, d]
  | .jrIf k d => [0x20 + 8 * condNo k, d]
  | .jp t => [0xC3, lowOf t, highOf t]
  | .jpIf k t => [0xC2 + 8 * condNo k, lowOf t, highOf t]
  | .call t => [0xCD, lowOf t, highOf t]
  | .ret => [0xC9]
  | .retIf k => [0xC0 + 8 * condNo k]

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
  else if x == 0x08 then some (.ldSpAt (w ++ y))
  else if x == 0x12 then some .ldAtDe
  else if x == 0x1A then some .ldADe
  else if x == 0x37 then some .scf
  else if x == 0xC3 then some (.jp (w ++ y))
  else if x == 0xD6 then some (.subN y)
  else if x == 0xDE then some (.sbcN y)
  else if x == 0xE0 then some (.ldhTo y)
  else if x == 0xEA then some (.ldAtA (w ++ y))
  else if x == 0xF9 then some .ldSpHl
  else if x == 0xFA then some (.ldAAt (w ++ y))
  else if x == 0xC9 then some .ret
  else if x == 0xCD then some (.call (w ++ y))
  else if x == 0xE6 then some (.andN y)
  else if x == 0xF0 then some (.ldhA y)
  else if x == 0xFE then some (.cpN y)
  else if x &&& 0xE7 == 0x20 then some (.jrIf (condition cc) y)
  else if x &&& 0xE7 == 0xC0 then some (.retIf (condition cc))
  else if x &&& 0xE7 == 0xC2 then some (.jpIf (condition cc) (w ++ y))
  else if x &&& 0xCF == 0x01 && pp != 3 then some (.ldP (pair pp) (w ++ y))
  else if x &&& 0xCF == 0x03 && pp != 3 then some (.incP (pair pp))
  else if x &&& 0xCF == 0x0B && pp != 3 then some (.decP (pair pp))
  else if x &&& 0xC7 == 0x05 then (reg mid).map .dec
  else if x &&& 0xF8 == 0x80 then (reg low).map .add
  else if x &&& 0xF8 == 0x88 then (reg low).map .adc
  else if x &&& 0xF8 == 0xA8 then (reg low).map .xor_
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
    else if y &&& 0xF8 == 0x30 then r.map .swap
    else if y &&& 0xF8 == 0x20 then r.map .sla
    else if y &&& 0xF8 == 0x10 then r.map .rl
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

/-- a + v + k, and the flags that it sets. -/
def plus (s : Cpu) (v : Byte) (k : Bool) : Cpu :=
  let k8 := (BitVec.ofBool k).zeroExtend 8
  let r := s.a + v + k8
  { s with
    a := r, fz := r == 0, fn := false
    fh := (15#8).ult ((s.a &&& 15) + (v &&& 15) + k8)
    fc := (s.a.zeroExtend 9 + v.zeroExtend 9 + (BitVec.ofBool k).zeroExtend 9).msb }

/-- r after a shift: v is its new value, and k the bit that fell out. -/
def shifted (s : Cpu) (r : Reg) (v : Byte) (k : Bool) : Cpu := { s.set r v with fz := v == 0, fn := false, fh := false, fc := k }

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
  | .srl r => s.shifted r ((s.get r).extractLsb' 1 7 |>.zeroExtend 8) ((s.get r).getLsbD 0)
  | .sla r => s.shifted r ((s.get r).extractLsb' 0 7 ++ 0#1) (s.get r).msb
  | .rl r => s.shifted r ((s.get r).extractLsb' 0 7 ++ BitVec.ofBool s.fc) (s.get r).msb
  | .swap r => s.shifted r ((s.get r).extractLsb' 0 4 ++ (s.get r).extractLsb' 4 4) false
  | .scf => { s with fn := false, fh := false, fc := true }
  | .add r => s.plus (s.get r) false
  | .adc r => s.plus (s.get r) s.fc
  | .xor_ r => { s with a := s.a ^^^ s.get r, fz := (s.a ^^^ s.get r) == 0, fn := false, fh := false, fc := false }
  | .subN n => s.minus n false
  | .sbcN n => s.minus n s.fc
  | .dec r => { s.set r (s.get r - 1) with fz := s.get r - 1 == 0, fn := true, fh := s.get r &&& 15 == 0 }
  | .incP p => s.setPair p (highOf (s.getPair p + 1)) (lowOf (s.getPair p + 1))
  | .decP p => s.setPair p (highOf (s.getPair p - 1)) (lowOf (s.getPair p - 1))
  | .ldP p n => s.setPair p (highOf n) (lowOf n)
  | .ldAAt p => { s with a := s.read p }
  | .ldAtA p => { s with ram := write s.ram p s.a }
  | .ldSpAt p => { s with ram := write (write s.ram p (lowOf s.sp)) (p + 1) (highOf s.sp) }
  | .ldSpHl => { s with sp := s.hl }
  | .ldAtDe => { s with ram := write s.ram (s.d ++ s.e) s.a }
  | .ldADe => { s with a := s.read (s.d ++ s.e) }
  | .ldhTo n => { s with ram := write s.ram (0xFF#8 ++ n) s.a }
  | .jp t => { s with pc := t }
  | .jpIf k t => { s with pc := if s.test k then t else s.pc }
  | .rrca => { s with a := s.a.rotateRight 1, fz := false, fn := false, fh := false, fc := s.a.getLsbD 0 }
  | .push p => s.pushed (s.getPair p)
  | .pop p => { s.setPair p (s.read (s.sp + 1)) (s.read s.sp) with sp := s.sp + 2 }
  | .jr d => { s with pc := s.pc + d.signExtend 16 }
  | .jrIf k d => { s with pc := if s.test k then s.pc + d.signExtend 16 else s.pc }
  | .call t => { s.pushed s.pc with pc := t }
  | .ret => { s with pc := s.top, sp := s.sp + 2 }
  | .retIf k => { s with pc := if s.test k then s.top else s.pc, sp := if s.test k then s.sp + 2 else s.sp }

def size : Instr → Word
  | .ldN .. | .ldhA _ | .ldhTo _ | .cpN _ | .subN _ | .sbcN _ | .andN _ | .bit7 _ | .res7 _ | .srl _ | .swap _ | .sla _ | .rl _
  | .jr _ | .jrIf .. => 2
  | .call _ | .jp _ | .jpIf .. | .ldP .. | .ldAAt _ | .ldAtA _ | .ldSpAt _ => 3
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
