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

/-- t.ram is s.ram, but for the n bytes below the stack, which nothing reads again. What the reader notes down lies below those. -/
def Keeps (n : Word) (s t : Cpu) : Prop := ∀ x : Word, (s.sp.ule x || x.ult (s.sp - n)) = true → t.ram x = s.ram x

theorem pushed_keeps (s : Cpu) (v : Word) (above : (0xC100#16).ult s.sp) : Keeps 2 s (s.pushed v) := by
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
  d : t.d = s.d
  ram : Keeps 2 s t

theorem call_getb {s : Cpu} {e : Word} (f : Fits s e) (at_ : fetch s.pc = some (.call 0x340C#16)) :
    Ends (fun t => (s.hl = e ∧ Refuses 1 t) ∨ (s.hl ≠ e ∧ Next s t (s.pc + 3))) s := by
  obtain ⟨low, high, from_, upto, end_, above, below⟩ := f
  refine Ends.step _ at_ ?_
  generalize u1 : exec { s with pc := s.pc + size (.call 0x340C#16) } (.call 0x340C#16) = u
  have hu : u = { Cpu.pushed { s with pc := s.pc + 3 } (s.pc + 3) with pc := 0x340C#16 } := u1.symm
  have uk : Keeps 2 s u := by
    rw [hu]; exact pushed_keeps { s with pc := s.pc + 3 } (s.pc + 3) above
  have ut : u.top = s.pc + 3 := by
    rw [hu]; exact top_pushed { s with pc := s.pc + 3 } (s.pc + 3) above below
  have usp : u.sp = s.sp - 2 := by rw [hu]; rfl
  have uhl : u.hl = s.hl := by rw [hu]; rfl
  have ub : u.b = s.b := by rw [hu]; rfl
  have uc : u.c = s.c := by rw [hu]; rfl
  have ud : u.d = s.d := by rw [hu]; rfl
  have upc : u.pc = 0x340C#16 := by rw [hu]
  -- `getb` needs two bytes of stack less room than its caller, so its own bounds are a little lower
  have r1 := uk 0xFF80#16 (by bv_decide)
  have r2 := uk 0xFF81#16 (by bv_decide)
  have r3 := uk s.hl (by bv_decide)
  have g : FitsLow u e := ⟨by rw [r1]; exact low, by rw [r2]; exact high, by rw [uhl]; exact from_⟩
  by_cases n : s.hl = e
  · exact (getb_end g upc (by rw [uhl]; exact n)).then fun t k => Ends.now (Or.inl ⟨n, k⟩)
  · refine (getb_some g upc (by rw [uhl]; exact n)).then fun t k => Ends.now (Or.inr ⟨n, ?_⟩)
    refine ⟨by rw [k.pc, ut], by rw [k.sp, usp]; bv_decide, by rw [k.a, uhl, r3], by rw [k.hl, uhl], by rw [k.b, ub], by rw [k.c, uc], by rw [k.de.1, ud], ?_⟩
    intro x hx
    rw [k.ram]
    exact uk x hx

theorem fetchedC : fetch 0x342A#16 = some (.call 0x340C#16) ∧ fetch 0x342D#16 = some (.ld .c .a) ∧ fetch 0x342E#16 = some (.ldN .b 0#8)
    ∧ fetch 0x3430#16 = some (.bit7 .a) ∧ fetch 0x3432#16 = some (.retIf .z) ∧ fetch 0x3433#16 = some (.call 0x340C#16)
    ∧ fetch 0x3436#16 = some (.or_ .a) ∧ fetch 0x3437#16 = some (.jrIf .z 0x1F#8) ∧ fetch 0x3439#16 = some (.push .af)
    ∧ fetch 0x343A#16 = some (.andN 0x7F#8) ∧ fetch 0x343C#16 = some (.srl .a) ∧ fetch 0x343E#16 = some (.ld .b .a)
    ∧ fetch 0x343F#16 = some (.jrIf .c 2#8) ∧ fetch 0x3441#16 = some (.res7 .c) ∧ fetch 0x3443#16 = some (.pop .af)
    ∧ fetch 0x3444#16 = some (.bit7 .a) ∧ fetch 0x3446#16 = some (.retIf .z) ∧ fetch 0x3447#16 = some (.push .bc)
    ∧ fetch 0x3448#16 = some (.call 0x340C#16) ∧ fetch 0x344B#16 = some (.pop .bc) ∧ fetch 0x344C#16 = some (.or_ .a)
    ∧ fetch 0x344D#16 = some (.jrIf .z 9#8) ∧ fetch 0x344F#16 = some (.cpN 4#8) ∧ fetch 0x3451#16 = some (.jrIf .nc 5#8)
    ∧ fetch 0x3453#16 = some .rrca ∧ fetch 0x3454#16 = some .rrca ∧ fetch 0x3455#16 = some (.or_ .b)
    ∧ fetch 0x3456#16 = some (.ld .b .a) ∧ fetch 0x3457#16 = some .ret ∧ fetch 0x3458#16 = some (.ldN .b 2#8)
    ∧ fetch 0x345A#16 = some (.jr 0xA4#8) := by decide

attribute [local irreducible] fetch

macro "at_" i:term : tactic => `(tactic|
  (refine Ends.step $i (by simp only [fetchedC]) ?_
   simp only [exec, size, Cpu.set, Cpu.get, Cpu.minus, Cpu.shifted, Cpu.test, Cpu.pushed, Cpu.getPair, Cpu.setPair, BitVec.reduceAdd,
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

theorem top_kept {n : Word} {s t : Cpu} (k : Keeps n s t) (h : t.sp = s.sp) (above : (0xC100#16).ult s.sp) (below : s.sp.ule 0xD000#16) :
    t.top = s.top := by
  have c1 : (s.sp + 1).ult 0x8000#16 = false := by generalize s.sp = x at *; bv_decide
  have c2 : s.sp.ult 0x8000#16 = false := by generalize s.sp = x at *; bv_decide
  simp only [Cpu.top, Cpu.read, h, c1, c2, Bool.false_eq_true, if_false]
  rw [k _ (by generalize s.sp = x at *; bv_decide), k _ (by generalize s.sp = x at *; bv_decide)]

/-- It ended as the rule says: the length is in bc, hl is past it, and the caller's memory is as it was; or it refused for that reason. -/
def Reads (s : Cpu) (e : Word) (t : Cpu) : Prop :=
  match readLen s.ram s.hl e with
  | .no why => Refuses why t
  | .ok n p => t.pc = s.top ∧ t.sp = s.sp + 2 ∧ t.b ++ t.c = n ∧ t.hl = p ∧ Keeps 4 s t ∧ t.d = s.d

theorem bad {s : Cpu} (p : s.pc = 0x3458#16) : Ends (Refuses 2) s := by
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
  ram : Keeps 4 s t
  d : t.d = s.d

theorem third {s t : Cpu} {e : Word} (f : Fits s e) (room : (0xC110#16).ult s.sp) (m : Mid s t 0x3447#16 (s.hl + 2)) (n0 : s.hl ≠ e)
    (n1 : s.hl + 1 ≠ e) (hx : (s.ram s.hl).msb = true) (hy : (s.ram (s.hl + 1)).msb = true)
    (bc : t.b ++ t.c = (s.ram s.hl &&& 0x7F).zeroExtend 16 ||| (s.ram (s.hl + 1) &&& 0x7F).zeroExtend 16 <<< 7) :
    Ends (Reads s e) t := by
  obtain ⟨low, high, from_, upto, end_, above, below⟩ := f
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := t
  obtain ⟨mp, msp, mhl, mr, md⟩ := m
  replace md : d = s.d := md
  replace mp : pc = 0x3447#16 := mp
  replace msp : sp = s.sp := msp
  replace mhl : h ++ l = s.hl + 2 := mhl
  simp only at bc
  subst mp
  have hy0 : s.ram (s.hl + 1) ≠ 0 := by intro z; rw [z] at hy; simp at hy
  have abv : (0xC110#16).ult sp := by rw [msp]; exact room
  have blw : sp.ule 0xD000#16 := by rw [msp]; exact below
  have abv' : (0xC100#16).ult sp := by bv_decide
  have kp : ∀ x : Word, (sp.ule x || x.ult (sp - 4)) = true → (write (write ram (sp - 1) ((b ++ c).extractLsb' 8 8)) (sp - 2) ((b ++ c).extractLsb' 0 8)) x = s.ram x :=
    fun x hx => (pushed_keeps ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, 0, ram⟩ (b ++ c) abv' x (show (sp.ule x || x.ult (sp - 2)) = true by bv_decide)).trans (mr x (by rw [← msp]; exact hx))
  have here : s.ram (h ++ l) = s.ram (s.hl + 2) := by rw [mhl]
  have hs : (sp.ule (h ++ l) || (h ++ l).ult (sp - 4)) = true := by rw [mhl]; bv_decide
  at_ (.push .bc)
  refine Ends.then (call_getb (e := e) ⟨(kp _ (by bv_decide)).trans low, (kp _ (by bv_decide)).trans high, ?_, ?_, end_, ?_, ?_⟩ ?_) ?_
  · show (0xD000#16).ule (h ++ l)
    rw [mhl]; bv_decide
  · show (h ++ l).ule e
    rw [mhl]; bv_decide
  · show (0xC100#16).ult (sp - 2)
    bv_decide
  · show (sp - 2).ule 0xD000#16
    bv_decide
  · simp only [fetchedC]
  intro u k
  rcases k with ⟨q, r⟩ | ⟨q, k⟩
  · have q : s.hl + 2 = e := mhl.symm.trans q
    refine Ends.now ?_
    have rule : readLen s.ram s.hl e = .no 1 := by simp only [readLen, n0, hx, n1, hy0, hy, q, if_true, if_false, Bool.true_eq_false, or_false, false_or, or_true, true_or]
    simp only [Reads, rule]
    exact r
  replace q : s.hl + 2 ≠ e := fun z => q (mhl.trans z)
  obtain ⟨a2, b2, c2, d2, e2, h2, l2, fz2, fn2, fh2, fc2, sp2, pc2, ram2⟩ := u
  obtain ⟨kpc, ksp, ka, khl, kb, kc, kd, kr⟩ := k
  replace kd : d2 = s.d := Eq.trans kd md
  replace kpc : pc2 = 0x344B#16 := kpc
  replace ksp : sp2 = sp - 2 := ksp
  replace khl : h2 ++ l2 = s.hl + 3 := by
    have z : (h2 ++ l2 : Word) = (h ++ l : Word) + 1 := khl
    rw [z, mhl]; bv_decide
  replace ka : a2 = s.ram (s.hl + 2) := Eq.trans ka ((kp _ hs).trans here)
  replace kr : ∀ x : Word, ((sp - 2).ule x || x.ult (sp - 2 - 2)) = true → ram2 x = write (write ram (sp - 1) ((b ++ c).extractLsb' 8 8)) (sp - 2) ((b ++ c).extractLsb' 0 8) x := kr
  subst kpc ksp
  have R1 : ∀ v : Cpu, v.ram = ram2 → v.read (sp - 2 + 1) = (b ++ c).extractLsb' 8 8 :=
    fun v z => read_hi abv' blw fun x hx => by rw [z]; exact kr x (by bv_decide)
  have R2 : ∀ v : Cpu, v.ram = ram2 → v.read (sp - 2) = (b ++ c).extractLsb' 0 8 :=
    fun v z => read_lo abv' blw fun x hx => by rw [z]; exact kr x (by bv_decide)
  have all : ∀ x : Word, (s.sp.ule x || x.ult (s.sp - 4)) = true → ram2 x = s.ram x := by
    intro x hx
    rw [← msp] at hx
    exact (kr x (by bv_decide)).trans (kp x hx)
  have back : sp - 2 + 2 = s.sp := by rw [← msp]; bv_decide
  rw [(ends_with b c).1] at R2
  rw [(ends_with b c).2] at R1
  at_ (.pop .bc)
  rw [R1 _ rfl, R2 _ rfl]
  at_ (.or_ .a)
  at_ (.jrIf .z 9#8)
  simp only [BitVec.or_self]
  cases z0 : (a2 == 0)
  case true =>
    simp only [if_true]
    refine Ends.then (bad ?_) ?_
    · rfl
    intro v r
    replace z0 : s.ram (s.hl + 2) = 0 := by rw [← ka]; exact eq_of_beq z0
    refine Ends.now ?_
    have rule : readLen s.ram s.hl e = .no 2 := by simp only [readLen, n0, hx, n1, hy0, hy, q, z0, if_true, if_false, Bool.true_eq_false, or_false, false_or, or_true, true_or]
    simp only [Reads, rule]
    exact r
  replace z0 : s.ram (s.hl + 2) ≠ 0 := by rw [← ka]; exact fun z => by simp [z] at z0
  simp only [Bool.false_eq_true, if_false]
  at_ (.cpN 4#8)
  at_ (.jrIf .nc 5#8)
  have cmp : (a2.zeroExtend 9).ult ((4#8).zeroExtend 9 + (BitVec.ofBool false).zeroExtend 9) = a2.ult 4#8 := by bv_decide
  simp only [cmp]
  cases z4 : a2.ult 4#8
  case false =>
    simp only [Bool.not_false, if_true]
    refine Ends.then (bad ?_) ?_
    · rfl
    intro v r
    have z4 : 4#8 ≤ s.ram (s.hl + 2) := by rw [← ka]; bv_decide
    refine Ends.now ?_
    have rule : readLen s.ram s.hl e = .no 2 := by simp only [readLen, n0, hx, n1, hy0, hy, q, z0, z4, if_true, if_false, Bool.true_eq_false, or_false, false_or, or_true, true_or]
    simp only [Reads, rule]
    exact r
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  have z4' : ¬ 4#8 ≤ s.ram (s.hl + 2) := by rw [← ka]; bv_decide
  at_ .rrca
  at_ .rrca
  at_ (.or_ .b)
  at_ (.ld .b .a)
  at_ .ret
  refine Ends.now ?_
  have rule : readLen s.ram s.hl e = .ok ((s.ram s.hl &&& 0x7F).zeroExtend 16 ||| (s.ram (s.hl + 1) &&& 0x7F).zeroExtend 16 <<< 7
      ||| (s.ram (s.hl + 2)).zeroExtend 16 <<< 14) (s.hl + 3) := by
    simp only [readLen, n0, hx, n1, hy0, hy, q, z0, z4', if_true, if_false, Bool.true_eq_false, or_false, false_or, or_true, true_or]
  simp only [Reads, rule]
  refine ⟨top_kept (n := 4) all back above below, ?_, ?_, khl, all, kd⟩
  · rw [back]
  · rw [← bc, ← ka]
    clear all kr kp R1 R2 mr ka
    bv_decide

/-- From the `pop af` in the middle on: a second byte y was read, and bc holds the 14 bits so far. -/
theorem second {s t : Cpu} {e : Word} (f : Fits s e) (room : (0xC110#16).ult s.sp) (n0 : s.hl ≠ e) (n1 : s.hl + 1 ≠ e)
    (hx : (s.ram s.hl).msb = true) (hy0 : s.ram (s.hl + 1) ≠ 0) (tpc : t.pc = 0x3443#16) (tsp : t.sp = s.sp - 2)
    (thl : t.hl = s.hl + 2) (tk : Keeps 4 s t) (td : t.d = s.d) (ta : t.read (t.sp + 1) = s.ram (s.hl + 1))
    (bc : t.b ++ t.c = (s.ram s.hl &&& 0x7F).zeroExtend 16 ||| (s.ram (s.hl + 1) &&& 0x7F).zeroExtend 16 <<< 7) :
    Ends (Reads s e) t := by
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := t
  replace thl : h ++ l = s.hl + 2 := thl
  replace td : d = s.d := td
  simp only at tpc tsp ta bc
  subst tpc
  have back : sp + 2 = s.sp := by rw [tsp]; bv_decide
  have T : ∀ v : Cpu, v.ram = ram → v.read (sp + 1) = s.ram (s.hl + 1) := fun v z => by
    cases v; cases z; exact ta
  at_ (.pop .af)
  rw [T _ rfl]
  at_ (.bit7 .a)
  at_ (.retIf .z)
  cases hy : (s.ram (s.hl + 1)).msb
  · simp only [Bool.not_false, if_true]
    refine Ends.now ?_
    have rule : readLen s.ram s.hl e = .ok ((s.ram s.hl &&& 0x7F).zeroExtend 16 ||| (s.ram (s.hl + 1)).zeroExtend 16 <<< 7) (s.hl + 2) := by
      simp only [readLen, n0, hx, n1, hy0, hy, if_true, if_false, Bool.true_eq_false, or_false, false_or, or_true, true_or]
    simp only [Reads, rule]
    refine ⟨top_kept tk back f.above f.below, by rw [back], ?_, thl, tk, td⟩
    rw [bc]
    clear T ta
    bv_decide
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    exact third f room ⟨rfl, back, thl, tk, td⟩ n0 n1 hx hy bc

theorem join_odd (x y : Byte) (hx : x.msb = true) (h : (y &&& 0x7F#8).getLsbD 0 = true) :
    (((y &&& 0x7F#8).extractLsb' 1 7).zeroExtend 8 ++ x : BitVec (8 + 8)) = (x &&& 0x7F).zeroExtend 16 ||| (y &&& 0x7F).zeroExtend 16 <<< 7 := by
  bv_decide

theorem join_even (x y : Byte) (h : (y &&& 0x7F#8).getLsbD 0 = false) :
    (((y &&& 0x7F#8).extractLsb' 1 7).zeroExtend 8 ++ (x &&& 0x7F) : BitVec (8 + 8)) = (x &&& 0x7F).zeroExtend 16 ||| (y &&& 0x7F).zeroExtend 16 <<< 7 := by
  bv_decide

/-- **`compact` does what the rule says**, for every message, every place in it and every end. -/
theorem compact_reads {s : Cpu} {e : Word} (f : Fits s e) (room : (0xC110#16).ult s.sp) (p : s.pc = 0x342A#16) : Ends (Reads s e) s := by
  have ⟨low, high, from_, upto, end_, above, below⟩ := f
  refine Ends.then (call_getb f (by rw [p]; simp only [fetchedC])) ?_
  intro t k
  rcases k with ⟨q, r⟩ | ⟨n0, k⟩
  · refine Ends.now ?_
    have rule : readLen s.ram s.hl e = .no 1 := by simp only [readLen, q, if_true, if_false, Bool.true_eq_false, or_false, false_or, or_true, true_or]
    simp only [Reads, rule]
    exact r
  obtain ⟨a, b, c, d, e', h, l, fz, fn, fh, fc, sp, pc, ram⟩ := t
  obtain ⟨kpc, ksp, ka, khl, -, -, kd, kr⟩ := k
  replace kd : d = s.d := kd
  replace kpc : pc = 0x342D#16 := by have z : pc = s.pc + 3 := kpc; rw [z, p]; rfl
  replace ksp : sp = s.sp := ksp
  replace ka : a = s.ram s.hl := ka
  replace khl : h ++ l = s.hl + 1 := khl
  replace kr : ∀ x : Word, (s.sp.ule x || x.ult (s.sp - 2)) = true → ram x = s.ram x := kr
  subst kpc ksp
  at_ (.ld .c .a)
  at_ (.ldN .b 0#8)
  at_ (.bit7 .a)
  at_ (.retIf .z)
  cases xm : a.msb
  · simp only [Bool.not_false, if_true]
    have hx : (s.ram s.hl).msb = false := by rw [← ka]; exact xm
    refine Ends.now ?_
    have rule : readLen s.ram s.hl e = .ok ((s.ram s.hl).zeroExtend 16) (s.hl + 1) := by simp only [readLen, n0, hx, if_true, if_false, Bool.true_eq_false, or_false, false_or, or_true, true_or]
    simp only [Reads, rule]
    refine ⟨top_kept (n := 2) kr rfl above below, by trivial, ?_, khl, fun x hx => kr x (by bv_decide), kd⟩
    rw [← ka]
    clear kr
    bv_decide
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  have hx : (s.ram s.hl).msb = true := by rw [← ka]; exact xm
  have here : ram (h ++ l) = s.ram (s.hl + 1) := by rw [khl]; exact kr _ (by bv_decide)
  refine Ends.then (call_getb (e := e) ⟨(kr _ (by bv_decide)).trans low, (kr _ (by bv_decide)).trans high, ?_, ?_, end_, above, below⟩ ?_) ?_
  · show (0xD000#16).ule (h ++ l)
    rw [khl]; bv_decide
  · show (h ++ l).ule e
    rw [khl]; bv_decide
  · simp only [fetchedC]
  intro u k
  rcases k with ⟨q, r⟩ | ⟨q, k⟩
  · have q : s.hl + 1 = e := khl.symm.trans q
    refine Ends.now ?_
    have rule : readLen s.ram s.hl e = .no 1 := by simp only [readLen, n0, hx, q, if_true, if_false, Bool.true_eq_false, or_false, false_or, or_true, true_or]
    simp only [Reads, rule]
    exact r
  have n1 : s.hl + 1 ≠ e := fun z => q (khl.trans z)
  obtain ⟨a2, b2, c2, d2, e2, h2, l2, fz2, fn2, fh2, fc2, sp2, pc2, ram2⟩ := u
  obtain ⟨jpc, jsp, ja, jhl, jb, jc, jd, jr⟩ := k
  replace jd : d2 = s.d := Eq.trans jd kd
  replace jpc : pc2 = 0x3436#16 := jpc
  replace jsp : sp2 = s.sp := jsp
  replace ja : a2 = s.ram (s.hl + 1) := Eq.trans ja here
  replace jhl : h2 ++ l2 = s.hl + 2 := by
    have z : (h2 ++ l2 : Word) = (h ++ l : Word) + 1 := jhl
    rw [z, khl]; bv_decide
  replace jb : b2 = 0 := jb
  replace jc : c2 = a := jc
  replace jr : ∀ x : Word, (s.sp.ule x || x.ult (s.sp - 2)) = true → ram2 x = s.ram x := fun x hx => Eq.trans (jr x hx) (kr x hx)
  subst jpc jsp jb jc
  at_ (.or_ .a)
  at_ (.jrIf .z 0x1F#8)
  simp only [BitVec.or_self]
  cases y0 : (a2 == 0)
  case true =>
    simp only [if_true]
    refine Ends.then (bad ?_) ?_
    · rfl
    intro v r
    have y0 : s.ram (s.hl + 1) = 0 := by rw [← ja]; exact eq_of_beq y0
    refine Ends.now ?_
    have rule : readLen s.ram s.hl e = .no 2 := by simp only [readLen, n0, hx, n1, y0, if_true, if_false, Bool.true_eq_false, or_false, false_or, or_true, true_or]
    simp only [Reads, rule]
    exact r
  have hy0 : s.ram (s.hl + 1) ≠ 0 := by rw [← ja]; exact fun z => by simp [z] at y0
  simp only [Bool.false_eq_true, if_false]
  at_ (.push .af)
  have pk : ∀ (r : Word → Byte) (hi lo : Byte), (∀ x : Word, (s.sp.ule x || x.ult (s.sp - 2)) = true → r x = s.ram x) →
      ∀ x : Word, (s.sp.ule x || x.ult (s.sp - 4)) = true →
      write (write r (s.sp - 1) hi) (s.sp - 2) lo x = s.ram x := fun r hi lo hr x hx => by
    rw [write_other _ _ _ _ (by bv_decide), write_other _ _ _ _ (by bv_decide)]; exact hr x (by bv_decide)
  at_ (.andN 0x7F#8)
  at_ (.srl .a)
  at_ (.ld .b .a)
  at_ (.jrIf .c 2#8)
  cases c0 : (a2 &&& 0x7F#8).getLsbD 0
  case true =>
    simp only [if_true]
    refine second f room n0 n1 hx hy0 rfl rfl jhl (pk _ _ _ jr) jd ?_ ?_
    · refine (read_hi above below fun x _ => rfl).trans ?_
      rw [(ends_with _ _).2]; exact ja
    · rw [← ka, ← ja]
      exact join_odd _ _ xm c0
  simp only [Bool.false_eq_true, if_false]
  at_ (.res7 .c)
  refine second f room n0 n1 hx hy0 rfl rfl jhl (pk _ _ _ jr) jd ?_ ?_
  · refine (read_hi above below fun x _ => rfl).trans ?_
    rw [(ends_with _ _).2]; exact ja
  · rw [← ka, ← ja]
    exact join_even _ _ c0

#print axioms compact_reads
