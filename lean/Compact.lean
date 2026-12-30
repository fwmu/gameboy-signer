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

theorem fetchedC : fetch 0x1416#16 = some (.call 0x13F8#16) ∧ fetch 0x1419#16 = some (.ld .c .a) ∧ fetch 0x141A#16 = some (.ldN .b 0#8)
    ∧ fetch 0x141C#16 = some (.bit7 .a) ∧ fetch 0x141E#16 = some (.retIf .z) ∧ fetch 0x141F#16 = some (.call 0x13F8#16)
    ∧ fetch 0x1422#16 = some (.or_ .a) ∧ fetch 0x1423#16 = some (.jrIf .z 0x1F#8) ∧ fetch 0x1425#16 = some (.push .af)
    ∧ fetch 0x1426#16 = some (.andN 0x7F#8) ∧ fetch 0x1428#16 = some (.srl .a) ∧ fetch 0x142A#16 = some (.ld .b .a)
    ∧ fetch 0x142B#16 = some (.jrIf .c 2#8) ∧ fetch 0x142D#16 = some (.res7 .c) ∧ fetch 0x142F#16 = some (.pop .af)
    ∧ fetch 0x1430#16 = some (.bit7 .a) ∧ fetch 0x1432#16 = some (.retIf .z) ∧ fetch 0x1433#16 = some (.push .bc)
    ∧ fetch 0x1434#16 = some (.call 0x13F8#16) ∧ fetch 0x1437#16 = some (.pop .bc) ∧ fetch 0x1438#16 = some (.or_ .a)
    ∧ fetch 0x1439#16 = some (.jrIf .z 9#8) ∧ fetch 0x143B#16 = some (.cpN 4#8) ∧ fetch 0x143D#16 = some (.jrIf .nc 5#8)
    ∧ fetch 0x143F#16 = some .rrca ∧ fetch 0x1440#16 = some .rrca ∧ fetch 0x1441#16 = some (.or_ .b)
    ∧ fetch 0x1442#16 = some (.ld .b .a) ∧ fetch 0x1443#16 = some .ret ∧ fetch 0x1444#16 = some (.ldN .b 2#8)
    ∧ fetch 0x1446#16 = some (.jr 0xA4#8) := by decide

attribute [local irreducible] fetch

macro "at_" i:term : tactic => `(tactic|
  (refine Ends.step $i (by simp only [fetchedC]) ?_
   simp only [exec, size, Cpu.set, Cpu.get, Cpu.minus, Cpu.test, Cpu.pushed, Cpu.getPair, Cpu.setPair, BitVec.reduceAdd,
     BitVec.reduceSignExtend]))

theorem read_hi {s : Cpu} {r : Word → Byte} {sp : Word} {u v : Byte} (above : (0xC100#16).ult sp) (below : sp.ule 0xD000#16)
    (h : ∀ x, (sp - 2).ule x → s.ram x = write (write r (sp - 1) u) (sp - 2) v x) : s.read (sp - 2 + 1) = u := by
  have q : sp - 2 + 1 = sp - 1 := by bv_decide
  have c1 : (sp - 1).ult 0x8000#16 = false := by bv_decide
  have c3 : sp - 1 ≠ sp - 2 := by bv_decide
  simp only [Cpu.read, q, c1, Bool.false_eq_true, if_false]
  rw [h _ (by bv_decide), write_other _ _ _ _ c3, write_here _ _ _ c1]

theorem read_lo {s : Cpu} {r : Word → Byte} {sp : Word} {u v : Byte} (above : (0xC100#16).ult sp) (below : sp.ule 0xD000#16)
    (h : ∀ x, (sp - 2).ule x → s.ram x = write (write r (sp - 1) u) (sp - 2) v x) : s.read (sp - 2) = v := by
  have c2 : (sp - 2).ult 0x8000#16 = false := by bv_decide
  simp only [Cpu.read, c2, Bool.false_eq_true, if_false]
  rw [h _ (by bv_decide), write_here _ _ _ c2]

theorem top_kept {s t : Cpu} (k : Keeps s t) (h : t.sp = s.sp) (above : (0xC100#16).ult s.sp) (below : s.sp.ule 0xD000#16) :
    t.top = s.top := by
  have c1 : (s.sp + 1).ult 0x8000#16 = false := by generalize s.sp = x at *; bv_decide
  have c2 : s.sp.ult 0x8000#16 = false := by generalize s.sp = x at *; bv_decide
  simp only [Cpu.top, Cpu.read, h, c1, c2, Bool.false_eq_true, if_false]
  rw [k _ (by generalize s.sp = x at *; bv_decide), k _ (by generalize s.sp = x at *; bv_decide)]

/-- It ended as the rule says: the length is in bc, hl is past it, and the caller's memory is as it was; or it refused for that reason. -/
def Reads (s : Cpu) (e : Word) (t : Cpu) : Prop :=
  match readLen s.ram s.hl e with
  | .no why => Refuses why t
  | .ok n p => t.pc = s.top ∧ t.sp = s.sp + 2 ∧ t.b ++ t.c = n ∧ t.hl = p ∧ Keeps s t

theorem bad {s : Cpu} (p : s.pc = 0x1444#16) : Ends (Refuses 2) s := by
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := s
  simp only at p
  subst p
  at_ (.ldN .b 2#8)
  at_ (.jr 0xA4#8)
  exact Ends.now ⟨rfl, rfl⟩

theorem or_self_zero (x : Byte) : (x ||| x == 0) = (x == 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; bv_decide

/-- What holds between the parts: the same stack, and hl on the byte after those that were read. -/
structure Mid (s t : Cpu) (at_ hl : Word) : Prop where
  pc : t.pc = at_
  sp : t.sp = s.sp
  hl : t.hl = hl
  ram : Keeps s t

theorem third {s t : Cpu} {e : Word} (f : Fits s e) (room : (0xC110#16).ult s.sp) (m : Mid s t 0x1433#16 (s.hl + 2)) (n0 : s.hl ≠ e)
    (n1 : s.hl + 1 ≠ e) (hx : (s.ram s.hl).msb = true) (hy : (s.ram (s.hl + 1)).msb = true)
    (bc : t.b ++ t.c = (s.ram s.hl &&& 0x7F).zeroExtend 16 ||| (s.ram (s.hl + 1) &&& 0x7F).zeroExtend 16 <<< 7) :
    Ends (Reads s e) t := by
  sorry

theorem compact_reads {s : Cpu} {e : Word} (f : Fits s e) (room : (0xC110#16).ult s.sp) (p : s.pc = 0x1416#16) : Ends (Reads s e) s := by
  sorry

#print axioms call_getb
