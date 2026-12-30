import Getb

/-! `compact` reads a length in Solana's form: seven bits to a byte, lowest first, up to three bytes and 65,535, and only the shortest way
to write it. -/

open Cpu

/-- What reading a length comes to: the length and where it ends, or why not. -/
inductive Got
  | ok (n p : Word)
  | no (why : Byte)

/-- **The rule itself**, for the bytes m from p up to e. This is what the ROM has to do. -/
def readLen (m : Word → Byte) (p e : Word) : Got :=
  let x := m p
  let y := m (p + 1)
  let z := m (p + 2)
  if p = e then .no 1
  else if x.msb = false then .ok (x.zeroExtend 16) (p + 1)
  else if p + 1 = e then .no 1
  else if y = 0 then .no 2
  else if y.msb = false then .ok ((x &&& 0x7F).zeroExtend 16 ||| y.zeroExtend 16 <<< 7) (p + 2)
  else if p + 2 = e then .no 1
  else if z = 0 ∨ 4#8 ≤ z then .no 2
  else .ok ((x &&& 0x7F).zeroExtend 16 ||| (y &&& 0x7F).zeroExtend 16 <<< 7 ||| z.zeroExtend 16 <<< 14) (p + 3)

theorem write_other (m : Word → Byte) (p q : Word) (v : Byte) (h : q ≠ p) : Cpu.write m p v q = m q := by
  simp [Cpu.write, h]
theorem write_here (m : Word → Byte) (p : Word) (v : Byte) (h : p.ult 0x8000#16 = false) : Cpu.write m p v p = v := by
  simp only [Cpu.write, h, beq_self_eq_true, Bool.not_false, Bool.and_self, if_true]

/-- What is pushed is what `ret` and `pop` find. -/
theorem top_pushed (s : Cpu) (v : Word) (above : (0xC100#16).ult s.sp) (below : s.sp.ule 0xD000#16) : (s.pushed v).top = v := by
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := s
  simp only at above below
  have q : sp - 2 + 1 = sp - 1 := by bv_decide
  have c1 : (sp - 1).ult 0x8000#16 = false := by bv_decide
  have c2 : (sp - 2).ult 0x8000#16 = false := by bv_decide
  have c3 : sp - 1 ≠ sp - 2 := by bv_decide
  simp only [Cpu.top, Cpu.pushed, Cpu.read, q, c1, c2, Bool.false_eq_true, if_false]
  rw [write_other _ _ _ _ c3, write_here _ _ _ c1, write_here _ _ _ c2]
  bv_decide

/-- t.ram is s.ram, but for the few bytes below the stack, which nothing reads again. -/
def Keeps (s t : Cpu) : Prop := ∀ x : Word, s.sp.ule x → t.ram x = s.ram x

theorem pushed_keeps (s : Cpu) (v : Word) (above : (0xC100#16).ult s.sp) : Keeps s (s.pushed v) := by
  intro x hx
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := s
  simp only at above hx
  have c1 : x ≠ sp - 1 := by bv_decide
  have c2 : x ≠ sp - 2 := by bv_decide
  simp only [Cpu.pushed]
  rw [write_other _ _ _ _ c2, write_other _ _ _ _ c1]

/-- `call getb` came back, to `to`. -/
structure Next (s t : Cpu) (to : Word) : Prop where
  pc : t.pc = to
  sp : t.sp = s.sp
  a : t.a = s.ram s.hl
  hl : t.hl = s.hl + 1
  b : t.b = s.b
  c : t.c = s.c
  ram : Keeps s t

theorem call_getb {s : Cpu} {e : Word} (f : Fits s e) (at_ : fetch s.pc = some (.call 0x13F8#16)) :
    Ends (fun t => (s.hl = e ∧ Refuses 1 t) ∨ (s.hl ≠ e ∧ Next s t (s.pc + 3))) s := by
  obtain ⟨low, high, from_, upto, end_, above, below⟩ := f
  refine Ends.step _ at_ ?_
  generalize u1 : exec { s with pc := s.pc + size (.call 0x13F8#16) } (.call 0x13F8#16) = u
  have hu : u = { Cpu.pushed { s with pc := s.pc + 3 } (s.pc + 3) with pc := 0x13F8#16 } := u1.symm
  have uk : Keeps s u := by
    rw [hu]; exact pushed_keeps { s with pc := s.pc + 3 } (s.pc + 3) above
  have ut : u.top = s.pc + 3 := by
    rw [hu]; exact top_pushed { s with pc := s.pc + 3 } (s.pc + 3) above below
  have usp : u.sp = s.sp - 2 := by rw [hu]; rfl
  have uhl : u.hl = s.hl := by rw [hu]; rfl
  have ub : u.b = s.b := by rw [hu]; rfl
  have uc : u.c = s.c := by rw [hu]; rfl
  have upc : u.pc = 0x13F8#16 := by rw [hu]
  -- `getb` needs two bytes of stack less room than its caller, so its own bounds are a little lower
  have r1 := uk 0xFF80#16 (by bv_decide)
  have r2 := uk 0xFF81#16 (by bv_decide)
  have r3 := uk s.hl (by bv_decide)
  have g : FitsLow u e := ⟨by rw [r1]; exact low, by rw [r2]; exact high, by rw [uhl]; exact from_⟩
  by_cases n : s.hl = e
  · exact (getb_end g upc (by rw [uhl]; exact n)).then fun t k => Ends.now (Or.inl ⟨n, k⟩)
  · refine (getb_some g upc (by rw [uhl]; exact n)).then fun t k => Ends.now (Or.inr ⟨n, ?_⟩)
    refine ⟨by rw [k.pc, ut], by rw [k.sp, usp]; bv_decide, by rw [k.a, uhl, r3], by rw [k.hl, uhl], by rw [k.b, ub], by rw [k.c, uc], ?_⟩
    intro x hx
    rw [k.ram]
    exact uk x hx

#print axioms call_getb
