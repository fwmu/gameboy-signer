/-! A model of the Game Boy's CPU, the SM83. So far it has only the instructions that the proofs need, and it leaves
out the two flags that none of them reads. It runs bytes from memory, as the CPU does, and not a list of instructions. -/

structure Cpu where
  a : BitVec 8
  b : BitVec 8
  c : BitVec 8
  h : BitVec 8
  l : BitVec 8
  carry : Bool
  sp : BitVec 16
  pc : BitVec 16
  mem : BitVec 16 → BitVec 8

namespace Cpu
def hl (s : Cpu) : BitVec 16 := s.h ++ s.l
def bc (s : Cpu) : BitVec 16 := s.b ++ s.c
/-- Where `ret` goes. -/
def back (s : Cpu) : BitVec 16 := s.mem (s.sp + 1) ++ s.mem s.sp
end Cpu

def hi (x : BitVec 16) : BitVec 8 := x.extractLsb' 8 8
def lo (x : BitVec 16) : BitVec 8 := x.extractLsb' 0 8

/-- Whether x + y needs a 17th bit. -/
def carries (x y : BitVec 16) : Bool := (x.zeroExtend 17 + y.zeroExtend 17).msb
/-- Whether x - y - k is below 0. -/
def borrows (x y : BitVec 8) (k : Bool) : Bool :=
  (x.zeroExtend 9).ult (y.zeroExtend 9 + (BitVec.ofBool k).zeroExtend 9)

inductive Instr
  | addHlBc
  | jrC (by_ : BitVec 8)
  | ldhA (at_ : BitVec 8)
  | subL
  | sbcH
  | retNc

def encode : Instr → List (BitVec 8)
  | .addHlBc => [0x09]
  | .jrC d => [0x38, d]
  | .ldhA n => [0xF0, n]
  | .subL => [0x95]
  | .sbcH => [0x9C]
  | .retNc => [0xD0]

/-- The instruction that starts with byte x, when y follows it. -/
def decode (x y : BitVec 8) : Option Instr :=
  if x = 0x09#8 then some .addHlBc
  else if x = 0x38#8 then some (.jrC y)
  else if x = 0xF0#8 then some (.ldhA y)
  else if x = 0x95#8 then some .subL
  else if x = 0x9C#8 then some .sbcH
  else if x = 0xD0#8 then some .retNc
  else none

def exec (s : Cpu) : Instr → Cpu
  | .addHlBc => { s with h := hi (s.hl + s.bc), l := lo (s.hl + s.bc), carry := carries s.hl s.bc, pc := s.pc + 1#16 }
  | .jrC d => { s with pc := if s.carry then s.pc + 2#16 + d.signExtend 16 else s.pc + 2#16 }
  | .ldhA n => { s with a := s.mem (0xFF#8 ++ n), pc := s.pc + 2#16 }
  | .subL => { s with a := s.a - s.l, carry := borrows s.a s.l false, pc := s.pc + 1#16 }
  | .sbcH => { s with a := s.a - s.h - (BitVec.ofBool s.carry).zeroExtend 8, carry := borrows s.a s.h s.carry, pc := s.pc + 1#16 }
  | .retNc => if s.carry then { s with pc := s.pc + 1#16 } else { s with pc := s.back, sp := s.sp + 2#16 }

/-- One instruction. A byte that the model doesn't know stops it. -/
def step (s : Cpu) : Cpu :=
  match decode (s.mem s.pc) (s.mem (s.pc + 1#16)) with
  | some i => exec s i
  | none => s

def run : Nat → Cpu → Cpu
  | 0, s => s
  | n + 1, s => run n (step s)
