import Counts

/-! What a `call` to each routine comes to, for the one who calls. The main loop is made of these. -/

open Cpu

/-- Right after `call to`: the return address is on the stack, and all else is as it was. -/
structure Called (s u : Cpu) (to : Word) : Prop where
  pc : u.pc = to
  sp : u.sp = s.sp - 2
  top : u.top = s.pc + 3
  a : u.a = s.a
  b : u.b = s.b
  c : u.c = s.c
  d : u.d = s.d
  e : u.e = s.e
  hl : u.hl = s.hl
  ram : Keeps 2 s u

theorem calls {P : Cpu → Prop} {s : Cpu} {to : Word} (at_ : fetch s.pc = some (.call to)) (above : (0xC100#16).ult s.sp)
    (below : s.sp.ule 0xD000#16) (k : ∀ u, Called s u to → Ends P u) : Ends P s := by
  refine Ends.step _ at_ (k _ ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩)
  · exact top_pushed { s with pc := s.pc + 3 } (s.pc + 3) above below
  · exact pushed_keeps { s with pc := s.pc + 3 } (s.pc + 3) above

/-- The message's end, and the bounds, are the same for the routine. -/
theorem Called.fits {s u : Cpu} {to e : Word} (k : Called s u to) (f : Fits s e) (room : (0xC120#16).ult s.sp) : Fits u e := by
  obtain ⟨low, high, from_, upto, end_, above, below⟩ := f
  have sp := k.sp
  refine ⟨(k.ram _ (by bv_decide)).trans low, (k.ram _ (by bv_decide)).trans high, ?_, ?_, end_, ?_, ?_⟩
  · rw [k.hl]; exact from_
  · rw [k.hl]; exact upto
  · rw [sp]; bv_decide
  · rw [sp]; bv_decide

theorem readLen_same {m n : Word → Byte} {p e : Word} (h0 : m p = n p) (h1 : m (p + 1) = n (p + 1)) (h2 : m (p + 2) = n (p + 2)) :
    readLen m p e = readLen n p e := by
  simp only [readLen, h0, h1, h2]

/-- `call compact`. -/
def ReadsHere (s : Cpu) (e : Word) (t : Cpu) : Prop :=
  match readLen s.ram s.hl e with
  | .no why => Refuses why t
  | .ok n p => t.pc = s.pc + 3 ∧ t.sp = s.sp ∧ t.b ++ t.c = n ∧ t.hl = p ∧ Keeps 6 s t ∧ t.d = s.d

theorem call_compact {s : Cpu} {e : Word} (f : Fits s e) (room : (0xC120#16).ult s.sp) (at_ : fetch s.pc = some (.call 0x342A#16)) :
    Ends (ReadsHere s e) s := by
  refine calls at_ f.above f.below fun u k => ?_
  have sp := k.sp
  have from_ := f.from_
  have upto := f.upto
  have end_ := f.end_
  have below := f.below
  refine (compact_reads (k.fits f room) (by rw [sp]; bv_decide) k.pc).then fun t r => Ends.now ?_
  have same : readLen u.ram u.hl e = readLen s.ram s.hl e := by
    rw [k.hl]
    exact readLen_same (k.ram _ (by bv_decide)) (k.ram _ (by bv_decide)) (k.ram _ (by bv_decide))
  simp only [Reads, same] at r
  simp only [ReadsHere]
  cases q : readLen s.ram s.hl e with
  | no why => simp only [q] at r; exact r
  | ok n p =>
    simp only [q] at r
    obtain ⟨tpc, tsp, tbc, thl, tk, td⟩ := r
    refine ⟨tpc.trans k.top, ?_, tbc, thl, ?_, td.trans k.d⟩
    · rw [tsp, sp]; bv_decide
    · intro x hx
      exact (tk x (by rw [sp]; bv_decide)).trans (k.ram x (by bv_decide))

/-- `call skip`. -/
def SkipsHere (s : Cpu) (e : Word) (t : Cpu) : Prop :=
  if Fit s.hl s.bc e then
    t.pc = s.pc + 3 ∧ t.sp = s.sp ∧ t.hl = s.hl + s.bc ∧ t.b = s.b ∧ t.c = s.c ∧ t.d = s.d ∧ t.e = s.e ∧ Keeps 2 s t
  else Refuses 1 t

theorem call_skip {s : Cpu} {e : Word} (f : Fits s e) (room : (0xC120#16).ult s.sp) (at_ : fetch s.pc = some (.call 0x341C#16)) :
    Ends (SkipsHere s e) s := by
  refine calls at_ f.above f.below fun u k => ?_
  have g := k.fits f room
  refine (skip_reads g.low g.high k.pc).then fun t r => Ends.now ?_
  have bc : u.bc = s.bc := by simp only [Cpu.bc, k.b, k.c]
  simp only [Skips, k.hl, bc] at r
  simp only [SkipsHere]
  split at r
  case isTrue q =>
    rw [if_pos q]
    obtain ⟨tpc, tsp, thl, tb, tc, td, te, tr⟩ := r
    refine ⟨tpc.trans k.top, ?_, thl, tb.trans k.b, tc.trans k.c, td.trans k.d, te.trans k.e, ?_⟩
    · rw [tsp, k.sp]; bv_decide
    · intro x hx
      rw [tr]; exact k.ram x hx
  case isFalse q =>
    rw [if_neg q]; exact r

/-- `call count`. -/
def CountsHere (s t : Cpu) : Prop :=
  if Below s.a s.bc then
    t.pc = s.pc + 3 ∧ t.sp = s.sp ∧ t.a = s.a + s.c ∧ t.d = s.d ∧ t.hl = s.hl ∧ t.b = s.b ∧ t.c = s.c ∧ Keeps 2 s t
  else Refuses 7 t

theorem call_count {s : Cpu} (above : (0xC100#16).ult s.sp) (below : s.sp.ule 0xD000#16) (at_ : fetch s.pc = some (.call 0x346E#16)) :
    Ends (CountsHere s) s := by
  refine calls at_ above below fun u k => ?_
  refine (count_adds k.pc).then fun t r => Ends.now ?_
  have bc : u.bc = s.bc := by simp only [Cpu.bc, k.b, k.c]
  simp only [Counts, k.a, k.c, bc] at r
  simp only [CountsHere]
  split at r
  case isTrue q =>
    rw [if_pos q]
    obtain ⟨tpc, tsp, ta, td, thl, tb, tc, tr⟩ := r
    refine ⟨tpc.trans k.top, ?_, ta, td.trans k.d, thl.trans k.hl, tb.trans k.b, tc, ?_⟩
    · rw [tsp, k.sp]; bv_decide
    · intro x hx
      rw [tr]; exact k.ram x hx
  case isFalse q =>
    rw [if_neg q]; exact r

/-- `call times32`. -/
structure SizedHere (s t : Cpu) : Prop where
  pc : t.pc = s.pc + 3
  sp : t.sp = s.sp
  bc : t.bc = (s.ram 0xC008#16).zeroExtend 16 <<< 5
  hl : t.hl = s.hl
  d : t.d = s.d
  ram : Keeps 2 s t

theorem call_times32 {s : Cpu} (above : (0xC120#16).ult s.sp) (below : s.sp.ule 0xD000#16) (at_ : fetch s.pc = some (.call 0x345C#16)) :
    Ends (SizedHere s) s := by
  refine calls at_ (by bv_decide) below fun u k => ?_
  refine (times32_sizes k.pc).then fun t r => Ends.now ⟨r.pc.trans k.top, ?_, ?_, r.hl.trans k.hl, r.d.trans k.d, ?_⟩
  · rw [r.sp, k.sp]; bv_decide
  · rw [r.bc, k.ram _ (by bv_decide)]
  · intro x hx
    rw [r.ram]; exact k.ram x hx

#print axioms call_compact
#print axioms call_skip
#print axioms call_count
#print axioms call_times32
