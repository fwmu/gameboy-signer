import Sm83
import Std.Tactic.BVDecide
open Cpu

/-! `wipe` leaves nothing behind: whatever is in memory and in the registers before, after it all of the console's working memory,
screen memory and high memory is 0, and so is every register. Only the 64 bytes of the signature stay.

The Game Boy Color has more memory than addresses, so parts of it take turns. `Mach` is the CPU with those parts: what is written to
$FF70 picks which of 7 banks is at $D000, and what is written to $FF4F which of 2 is at $8000.

What the model takes for granted: the screen is off, since its memory can't be written while a line is drawn, and no interrupt comes. -/

structure Mach where
  cpu : Cpu
  /-- the banks for $D000 that aren't in, and those for $8000 -/
  work : Byte → Word → Byte
  pics : Byte → Word → Byte
  /-- which ones are in -/
  wb : Byte
  vb : Byte

def workNo (v : Byte) : Byte := if v &&& 7 = 0 then 1 else v &&& 7
def picNo (v : Byte) : Byte := v &&& 1

def InWork (q : Word) : Prop := 0xD000 ≤ q.toNat ∧ q.toNat < 0xE000
def InPic (q : Word) : Prop := 0x8000 ≤ q.toNat ∧ q.toNat < 0xA000
instance (q : Word) : Decidable (InWork q) := inferInstanceAs (Decidable (_ ∧ _))
instance (q : Word) : Decidable (InPic q) := inferInstanceAs (Decidable (_ ∧ _))

namespace Mach

/-- Bank b for $D000, in or not -/
def workOf (m : Mach) (b : Byte) (q : Word) : Byte := if b = m.wb then m.cpu.ram q else m.work b q
def picOf (m : Mach) (b : Byte) (q : Word) : Byte := if b = m.vb then m.cpu.ram q else m.pics b q

/-- Puts bank n at $D000. -/
def toWork (m : Mach) (n : Byte) : Mach :=
  { m with cpu := { m.cpu with ram := fun q => if InWork q then m.workOf n q else m.cpu.ram q }, work := m.workOf, wb := n }
/-- Puts bank n at $8000. -/
def toPic (m : Mach) (n : Byte) : Mach :=
  { m with cpu := { m.cpu with ram := fun q => if InPic q then m.picOf n q else m.cpu.ram q }, pics := m.picOf, vb := n }

/-- What instruction i does to the banks, after the CPU did it -/
def swap (m : Mach) : Instr → Mach
  | .ldhTo n => if n = 0x70 then m.toWork (workNo m.cpu.a) else if n = 0x4F then m.toPic (picNo m.cpu.a) else m
  | _ => m

def act (m : Mach) : Option Instr → Mach
  | some i => swap { m with cpu := exec { m.cpu with pc := m.cpu.pc + size i } i } i
  | none => m

/-- One instruction. -/
def step (m : Mach) : Mach := act m (fetch m.cpu.pc)

end Mach

inductive Runs (P : Mach → Prop) : Mach → Prop
  | now {m : Mach} (h : P m) : Runs P m
  | next {m : Mach} (h : Runs P m.step) : Runs P m

theorem Runs.then {P Q : Mach → Prop} {m : Mach} (h : Runs Q m) (k : ∀ t, Q t → Runs P t) : Runs P m := by
  induction h with
  | now q => exact k _ q
  | next _ ih => exact .next ih

theorem Runs.go {P : Mach → Prop} {m : Mach} (i : Instr) (p : Word) (f : fetch m.cpu.pc = some i) (e : m.cpu.pc + size i = p)
    (h : Runs P (Mach.swap { m with cpu := exec { m.cpu with pc := p } i } i)) : Runs P m := by
  subst e
  have k : m.step = _ := congrArg (Mach.act m) f
  exact .next (k ▸ h)

attribute [local irreducible] fetch

/-- The 10 bytes that clear from hl up to de are at p. -/
structure LoopAt (p : Word) : Prop where
  f0 : fetch p = some (.xor_ .a)
  f1 : fetch (p + 1#16) = some .ldAtHlInc
  f2 : fetch (p + 2#16) = some (.ld .a .l)
  f3 : fetch (p + 3#16) = some (.cp .e)
  f4 : fetch (p + 4#16) = some (.jrIf .nz 0xFA#8)
  f6 : fetch (p + 6#16) = some (.ld .a .h)
  f7 : fetch (p + 7#16) = some (.cp .d)
  f8 : fetch (p + 8#16) = some (.jrIf .nz 0xF6#8)

theorem write_at (r : Word → Byte) (p : Word) (v : Byte) (h : 0x8000 ≤ p.toNat) (q : Word) :
    write r p v q = if q = p then v else r q := by
  have k : p.ult 0x8000#16 = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega
  simp [write, k]

theorem same_byte (x y : Byte) : (x - y - (BitVec.ofBool false).zeroExtend 8 == 0) = decide (x = y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  bv_decide

/-- What stays the same while memory is cleared -/
structure Same (m t : Mach) : Prop where
  work : t.work = m.work
  pics : t.pics = m.pics
  wb : t.wb = m.wb
  vb : t.vb = m.vb

/-- One time round the loop -/
structure Once (p : Word) (m t : Mach) : Prop extends Same m t where
  ram : t.cpu.ram = write m.cpu.ram m.cpu.hl 0
  hl : t.cpu.hl = m.cpu.hl + 1
  de : t.cpu.d ++ t.cpu.e = m.cpu.d ++ m.cpu.e
  pc : t.cpu.pc = if m.cpu.hl + 1 = m.cpu.d ++ m.cpu.e then p + 10#16 else p

macro "pc" : tactic => `(tactic| (simp only [size]; bv_decide))
macro "tidy" : tactic => `(tactic|
  simp only [exec, Mach.swap, Cpu.set, Cpu.get, Cpu.minus, Cpu.hl, Cpu.test, same_byte, BitVec.xor_self])

theorem once {p : Word} (L : LoopAt p) {m : Mach} (hp : m.cpu.pc = p) : Runs (Once p m) m := by
  obtain ⟨⟨a, b, c, d, e, h, l, fz, fn, fh, fc, sp, pc, ram⟩, work, pics, wb, vb⟩ := m
  simp only at hp
  subst hp
  refine Runs.go _ (pc + 1#16) L.f0 (by pc) ?_
  tidy
  refine Runs.go _ (pc + 2#16) L.f1 (by pc) ?_
  tidy
  refine Runs.go _ (pc + 3#16) L.f2 (by pc) ?_
  tidy
  refine Runs.go _ (pc + 4#16) L.f3 (by pc) ?_
  tidy
  refine Runs.go _ (pc + 6#16) L.f4 (by pc) ?_
  tidy
  by_cases k : ((h ++ l : Word) + 1).extractLsb' 0 8 = e
  · simp only [k, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
    refine Runs.go _ (pc + 7#16) L.f6 (by pc) ?_
    tidy
    refine Runs.go _ (pc + 8#16) L.f7 (by pc) ?_
    tidy
    refine Runs.go _ (pc + 10#16) L.f8 (by pc) ?_
    tidy
    by_cases j : ((h ++ l : Word) + 1).extractLsb' 8 8 = d
    · have z : (h ++ l : Word) + 1 = (d ++ e : Word) := by bv_decide
      refine .now ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ?_, rfl, ?_⟩
      · simp only [Cpu.hl]; bv_decide
      · refine (if_neg ?_).trans (if_pos z).symm
        simp only [j, decide_true, Bool.not_true]
        exact Bool.false_ne_true
    · have z : (h ++ l : Word) + 1 ≠ (d ++ e : Word) := by intro z; apply j; bv_decide
      refine .now ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ?_, rfl, ?_⟩
      · simp only [Cpu.hl]; bv_decide
      · simp only [Cpu.hl, j, z, decide_false, Bool.not_false, if_true, if_false]; bv_decide
  · have z : (h ++ l : Word) + 1 ≠ (d ++ e : Word) := by intro z; apply k; bv_decide
    refine .now ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ?_, rfl, ?_⟩
    · simp only [Cpu.hl]; bv_decide
    · simp only [Cpu.hl, k, z, decide_false, Bool.not_false, if_true, if_false]; bv_decide

/-- From x up to y it is 0, and everything else is as it was. -/
structure Cleared (p x y : Word) (m t : Mach) : Prop extends Same m t where
  ram : ∀ q, t.cpu.ram q = if x.toNat ≤ q.toNat ∧ q.toNat < y.toNat then 0 else m.cpu.ram q
  pc : t.cpu.pc = p + 10#16

theorem clears {p : Word} (L : LoopAt p) (y : Word) : ∀ (n : Nat) (m : Mach) (x : Word), y.toNat - x.toNat = n → x.toNat < y.toNat →
    0x8000 ≤ x.toNat → m.cpu.pc = p → m.cpu.hl = x → m.cpu.d ++ m.cpu.e = y → Runs (Cleared p x y m) m := by
  intro n
  induction n with
  | zero => intro m x hn lt; omega
  | succ n ih =>
    intro m x hn lt low hp hx hy
    refine (once L hp).then fun t o => ?_
    have big := y.isLt
    have up : (x + 1).toNat = x.toNat + 1 := by
      have one : (1 : Word).toNat = 1 := rfl
      rw [BitVec.toNat_add, one]
      omega
    have r := o.ram
    have pcs := o.pc
    rw [hx] at r pcs
    rw [hy] at pcs
    by_cases stop : x + 1 = y
    · rw [if_pos stop] at pcs
      refine .now ⟨o.toSame, fun q => ?_, pcs⟩
      rw [r, write_at _ _ _ low]
      have yn : y.toNat = x.toNat + 1 := by rw [← stop, up]
      by_cases eq : q = x
      · have a : x.toNat ≤ q.toNat ∧ q.toNat < y.toNat := by rw [eq]; exact ⟨Nat.le_refl _, lt⟩
        rw [if_pos eq, if_pos a]
      · have ne : q.toNat ≠ x.toNat := fun k => eq (BitVec.eq_of_toNat_eq k)
        have a : ¬ (x.toNat ≤ q.toNat ∧ q.toNat < y.toNat) := by omega
        rw [if_neg eq, if_neg a]
    · rw [if_neg stop] at pcs
      have ne : (x + 1).toNat ≠ y.toNat := fun k => stop (BitVec.eq_of_toNat_eq k)
      refine (ih t (x + 1) (by omega) (by omega) (by omega) pcs (by rw [o.hl, hx]) (by rw [o.de, hy])).then fun u c => ?_
      refine .now ⟨⟨by rw [c.work, o.work], by rw [c.pics, o.pics], by rw [c.wb, o.wb], by rw [c.vb, o.vb]⟩, fun q => ?_, c.pc⟩
      rw [c.ram q, r, write_at _ _ _ low]
      by_cases eq : q = x
      · have a : x.toNat ≤ q.toNat ∧ q.toNat < y.toNat := by rw [eq]; exact ⟨Nat.le_refl _, lt⟩
        have b : ¬ ((x + 1).toNat ≤ q.toNat ∧ q.toNat < y.toNat) := by rw [eq]; omega
        rw [if_neg b, if_pos eq, if_pos a]
      · have ne : q.toNat ≠ x.toNat := fun k => eq (BitVec.eq_of_toNat_eq k)
        rw [if_neg eq]
        by_cases k : x.toNat ≤ q.toNat ∧ q.toNat < y.toNat
        · have b : (x + 1).toNat ≤ q.toNat ∧ q.toNat < y.toNat := by omega
          rw [if_pos k, if_pos b]
        · have b : ¬ ((x + 1).toNat ≤ q.toNat ∧ q.toNat < y.toNat) := by omega
          rw [if_neg k, if_neg b]

/-- Somewhere that a byte can be: at an address that is always the same memory, or in a bank -/
inductive Place
  | plain (q : Word)
  | work (b : Byte) (q : Word)
  | pic (b : Byte) (q : Word)

/-- The console's own memory: $C000 to $CFFF, seven banks for $D000 to $DFFF, two for $8000 to $9FFF, and $FF80 to $FFFE -/
def Place.Real : Place → Prop
  | .plain q => (0xC000 ≤ q.toNat ∧ q.toNat < 0xD000) ∨ (0xFF80 ≤ q.toNat ∧ q.toNat < 0xFFFF)
  | .work b q => (1 ≤ b.toNat ∧ b.toNat ≤ 7) ∧ InWork q
  | .pic b q => b.toNat ≤ 1 ∧ InPic q

/-- The 64 bytes of the signature -/
def Sig (q : Word) : Prop := 0xCEC0 ≤ q.toNat ∧ q.toNat < 0xCF00

def Mach.holds (m : Mach) : Place → Byte
  | .plain q => m.cpu.ram q
  | .work b q => m.workOf b q
  | .pic b q => m.picOf b q

/-- Got to p: all that Z says is 0, and the signature is the one of before. -/
structure Upto (m0 : Mach) (Z : Place → Prop) (p : Word) (m : Mach) : Prop where
  pc : m.cpu.pc = p
  zero : ∀ x, x.Real → Z x → m.holds x = 0
  sig : ∀ q, Sig q → m.cpu.ram q = m0.cpu.ram q

theorem toWork_holds (m : Mach) (n : Byte) (x : Place) (r : x.Real) : (m.toWork n).holds x = m.holds x := by
  cases x with
  | plain q =>
    have : ¬ InWork q := by simp only [Place.Real, InWork] at *; omega
    simp [Mach.holds, Mach.toWork, this]
  | work b q =>
    obtain ⟨-, k⟩ := r
    by_cases e : b = n <;> simp [Mach.holds, Mach.toWork, Mach.workOf, e, k]
  | pic b q =>
    have : ¬ InWork q := by simp only [Place.Real, InWork, InPic] at *; omega
    simp [Mach.holds, Mach.toWork, Mach.picOf, this]

theorem toPic_holds (m : Mach) (n : Byte) (x : Place) (r : x.Real) : (m.toPic n).holds x = m.holds x := by
  cases x with
  | plain q =>
    have : ¬ InPic q := by simp only [Place.Real, InPic] at *; omega
    simp [Mach.holds, Mach.toPic, this]
  | work b q =>
    have : ¬ InPic q := by simp only [Place.Real, InWork, InPic] at *; omega
    simp [Mach.holds, Mach.toPic, Mach.workOf, this]
  | pic b q =>
    obtain ⟨-, k⟩ := r
    by_cases e : b = n <;> simp [Mach.holds, Mach.toPic, Mach.picOf, e, k]

/-- Two machines with the same memory, except for the registers of the console at $FF00 to $FF7F -/
structure Alike (m t : Mach) : Prop extends Same m t where
  ram : ∀ q, ¬ (0xFF00 ≤ q.toNat ∧ q.toNat < 0xFF80) → t.cpu.ram q = m.cpu.ram q

theorem Alike.holds {m t : Mach} (a : Alike m t) (x : Place) (r : x.Real) : t.holds x = m.holds x := by
  cases x with
  | plain q => exact a.ram q (by simp only [Place.Real] at r; omega)
  | work b q =>
    have := a.ram q (by simp only [Place.Real, InWork] at r; omega)
    simp only [Mach.holds, Mach.workOf, a.wb, a.work, this]
  | pic b q =>
    have := a.ram q (by simp only [Place.Real, InPic] at r; omega)
    simp only [Mach.holds, Mach.picOf, a.vb, a.pics, this]

theorem io_ram (r : Word → Byte) (n v : Byte) (k : n.toNat < 0x80) (q : Word) (h : ¬ (0xFF00 ≤ q.toNat ∧ q.toNat < 0xFF80)) :
    write r (0xFF#8 ++ n) v q = r q := by
  have e : (0xFF#8 ++ n).toNat = 0xFF00 + n.toNat := by
    have : (0xFF#8 ++ n) = 0xFF00#16 + n.zeroExtend 16 := by bv_decide
    rw [this, BitVec.toNat_add, BitVec.toNat_setWidth]
    have := n.isLt
    simp only [BitVec.toNat_ofNat]
    omega
  rw [write_at _ _ _ (by omega), if_neg]
  intro z
  rw [z, e] at h
  omega

/-- The 6 bytes that set hl and de are at p, and the loop follows. -/
structure RangeAt (p x y : Word) : Prop where
  g0 : fetch p = some (.ldP .hl x)
  g3 : fetch (p + 3#16) = some (.ldP .de y)
  loop : LoopAt (p + 6#16)

theorem range {p x y : Word} (R : RangeAt p x y) (lt : x.toNat < y.toNat) (low : 0x8000 ≤ x.toNat) {m : Mach} (hp : m.cpu.pc = p) :
    Runs (Cleared (p + 6#16) x y m) m := by
  obtain ⟨⟨a, b, c, d, e, h, l, fz, fn, fh, fc, sp, pc, ram⟩, work, pics, wb, vb⟩ := m
  simp only at hp
  subst hp
  refine Runs.go _ (pc + 3#16) R.g0 (by pc) ?_
  simp only [exec, Mach.swap, Cpu.setPair]
  refine Runs.go _ (pc + 6#16) R.g3 (by pc) ?_
  simp only [exec, Mach.swap, Cpu.setPair]
  refine (clears R.loop y _ _ x rfl lt low rfl ?_ ?_).then fun t c => .now ⟨⟨c.work, c.pics, c.wb, c.vb⟩, c.ram, c.pc⟩
  · simp only [Cpu.hl, highOf, lowOf]; bv_decide
  · simp only [highOf, lowOf]; bv_decide

theorem plainRound {m0 m : Mach} {Z : Place → Prop} {p x y : Word} (u : Upto m0 Z p m) (R : RangeAt p x y) (lt : x.toNat < y.toNat)
    (low : 0xC000 ≤ x.toNat) (out : ∀ q : Word, x.toNat ≤ q.toNat → q.toNat < y.toNat → ¬ Sig q ∧ ¬ InWork q) :
    Runs (Upto m0 (fun w => Z w ∨ ∃ q, w = .plain q ∧ x.toNat ≤ q.toNat ∧ q.toNat < y.toNat) (p + 16#16)) m := by
  refine (range R lt (by omega) u.pc).then fun t c => .now ⟨?_, ?_, ?_⟩
  · rw [c.pc]; bv_decide
  · intro w r z
    have keep : (∀ q, w = .plain q → ¬ (x.toNat ≤ q.toNat ∧ q.toNat < y.toNat)) → t.holds w = m.holds w := by
      intro no
      cases w with
      | plain q => simp only [Mach.holds]; rw [c.ram, if_neg (no q rfl)]
      | work b q =>
        have : ¬ (x.toNat ≤ q.toNat ∧ q.toNat < y.toNat) := fun k => (out q k.1 k.2).2 r.2
        simp only [Mach.holds, Mach.workOf, c.wb, c.work]
        rw [c.ram, if_neg this]
      | pic b q =>
        have : ¬ (x.toNat ≤ q.toNat ∧ q.toNat < y.toNat) := by simp only [Place.Real, InPic] at r; omega
        simp only [Mach.holds, Mach.picOf, c.vb, c.pics]
        rw [c.ram, if_neg this]
    by_cases k : ∃ q, w = .plain q ∧ x.toNat ≤ q.toNat ∧ q.toNat < y.toNat
    · obtain ⟨q, e, k⟩ := k
      subst e
      simp only [Mach.holds]
      rw [c.ram, if_pos k]
    · rw [keep fun q e j => k ⟨q, e, j⟩]
      exact u.zero w r (z.resolve_right k)
  · intro q s
    rw [c.ram, if_neg fun k => (out q k.1 k.2).1 s]
    exact u.sig q s

/-- The 4 bytes that put bank k in are at p. -/
structure BankAt (p : Word) (k : Byte) (n : Byte) : Prop where
  h0 : fetch p = some (.ldN .a k)
  h2 : fetch (p + 2#16) = some (.ldhTo n)

theorem bankWork {m0 m : Mach} {Z : Place → Prop} {p : Word} {k : Byte} (u : Upto m0 Z p m) (B : BankAt p k 0x70#8) (hk : workNo k = k) :
    Runs (fun t => Upto m0 Z (p + 4#16) t ∧ t.wb = k ∧ t.cpu.a = k) m := by
  obtain ⟨⟨a, b, c, d, e, h, l, fz, fn, fh, fc, sp, pc, ram⟩, work, pics, wb, vb⟩ := m
  have hp := u.pc
  simp only at hp
  subst hp
  refine Runs.go _ (pc + 2#16) B.h0 (by pc) ?_
  simp only [exec, Mach.swap, Cpu.set]
  refine Runs.go _ (pc + 4#16) B.h2 (by pc) ?_
  simp only [exec, Mach.swap, if_pos (show (0x70#8 : Byte) = (0x70 : Byte) from rfl), hk]
  have al : Alike ⟨⟨a, b, c, d, e, h, l, fz, fn, fh, fc, sp, pc, ram⟩, work, pics, wb, vb⟩
      ⟨⟨k, b, c, d, e, h, l, fz, fn, fh, fc, sp, pc + 4#16, write ram (0xFF#8 ++ 0x70#8) k⟩, work, pics, wb, vb⟩ :=
    ⟨⟨rfl, rfl, rfl, rfl⟩, fun q o => io_ram ram 0x70#8 k (by decide) q o⟩
  refine .now ⟨⟨rfl, fun x r z => ?_, fun q s => ?_⟩, rfl, rfl⟩
  · rw [toWork_holds _ _ x r, al.holds x r]
    exact u.zero x r z
  · have o : ¬ InWork q := by simp only [Sig, InWork] at *; omega
    simp only [Mach.toWork, if_neg o]
    exact (al.ram q (by simp only [Sig] at s; omega)).trans (u.sig q s)

theorem bankPic {m0 m : Mach} {Z : Place → Prop} {p : Word} {k : Byte} (u : Upto m0 Z p m) (B : BankAt p k 0x4F#8) (hk : picNo k = k) :
    Runs (fun t => Upto m0 Z (p + 4#16) t ∧ t.vb = k) m := by
  obtain ⟨⟨a, b, c, d, e, h, l, fz, fn, fh, fc, sp, pc, ram⟩, work, pics, wb, vb⟩ := m
  have hp := u.pc
  simp only at hp
  subst hp
  refine Runs.go _ (pc + 2#16) B.h0 (by pc) ?_
  simp only [exec, Mach.swap, Cpu.set]
  refine Runs.go _ (pc + 4#16) B.h2 (by pc) ?_
  have ne : ¬ (0x4F#8 = (0x70 : Byte)) := by decide
  simp only [exec, Mach.swap, if_neg ne, if_pos (show (0x4F#8 : Byte) = (0x4F : Byte) from rfl), hk]
  have al : Alike ⟨⟨a, b, c, d, e, h, l, fz, fn, fh, fc, sp, pc, ram⟩, work, pics, wb, vb⟩
      ⟨⟨k, b, c, d, e, h, l, fz, fn, fh, fc, sp, pc + 4#16, write ram (0xFF#8 ++ 0x4F#8) k⟩, work, pics, wb, vb⟩ :=
    ⟨⟨rfl, rfl, rfl, rfl⟩, fun q o => io_ram ram 0x4F#8 k (by decide) q o⟩
  refine .now ⟨⟨rfl, fun x r z => ?_, fun q s => ?_⟩, rfl⟩
  · rw [toPic_holds _ _ x r, al.holds x r]
    exact u.zero x r z
  · have o : ¬ InPic q := by simp only [Sig, InPic] at *; omega
    simp only [Mach.toPic, if_neg o]
    exact (al.ram q (by simp only [Sig] at s; omega)).trans (u.sig q s)

theorem workRound {m0 m : Mach} {Z : Place → Prop} {p : Word} {k : Byte} (u : Upto m0 Z p m) (B : BankAt p k 0x70#8) (hk : workNo k = k)
    {r : Word} (R : RangeAt r 0xD000#16 0xE000#16) (hr : p + 4#16 = r) : Runs (Upto m0 (fun w => Z w ∨ ∃ q, w = .work k q) (p + 20#16)) m := by
  subst hr
  refine (bankWork u B hk).then fun s ⟨v, wb, _⟩ => ?_
  refine (range R (by decide) (by decide) v.pc).then fun t c => .now ⟨?_, ?_, ?_⟩
  · rw [c.pc]; bv_decide
  · intro w r z
    by_cases e : ∃ q, w = .work k q
    · obtain ⟨q, e⟩ := e
      subst e
      have i : (0xD000#16).toNat ≤ q.toNat ∧ q.toNat < (0xE000#16).toNat := r.2
      simp only [Mach.holds, Mach.workOf, c.wb, wb, if_true]
      rw [c.ram, if_pos i]
    · have old := v.zero w r (z.resolve_right e)
      rw [← old]
      cases w with
      | plain q =>
        have : ¬ ((0xD000#16).toNat ≤ q.toNat ∧ q.toNat < (0xE000#16).toNat) := by
          simp only [Place.Real, BitVec.toNat_ofNat] at *; omega
        simp only [Mach.holds]
        rw [c.ram, if_neg this]
      | work b q =>
        have : b ≠ s.wb := fun j => e ⟨q, by rw [j, wb]⟩
        simp only [Mach.holds, Mach.workOf, c.wb, c.work, if_neg this]
      | pic b q =>
        have : ¬ ((0xD000#16).toNat ≤ q.toNat ∧ q.toNat < (0xE000#16).toNat) := by
          simp only [Place.Real, InPic, BitVec.toNat_ofNat] at *; omega
        simp only [Mach.holds, Mach.picOf, c.vb, c.pics]
        rw [c.ram, if_neg this]
  · intro q g
    have : ¬ ((0xD000#16).toNat ≤ q.toNat ∧ q.toNat < (0xE000#16).toNat) := by
      simp only [Sig, BitVec.toNat_ofNat] at *; omega
    rw [c.ram, if_neg this]
    exact v.sig q g

theorem picRound {m0 m : Mach} {Z : Place → Prop} {p : Word} {k : Byte} (u : Upto m0 Z p m) (B : BankAt p k 0x4F#8) (hk : picNo k = k)
    {r : Word} (R : RangeAt r 0x8000#16 0xA000#16) (hr : p + 4#16 = r) : Runs (Upto m0 (fun w => Z w ∨ ∃ q, w = .pic k q) (p + 20#16)) m := by
  subst hr
  refine (bankPic u B hk).then fun s ⟨v, vb⟩ => ?_
  refine (range R (by decide) (by decide) v.pc).then fun t c => .now ⟨?_, ?_, ?_⟩
  · rw [c.pc]; bv_decide
  · intro w r z
    by_cases e : ∃ q, w = .pic k q
    · obtain ⟨q, e⟩ := e
      subst e
      have i : (0x8000#16).toNat ≤ q.toNat ∧ q.toNat < (0xA000#16).toNat := r.2
      simp only [Mach.holds, Mach.picOf, c.vb, vb, if_true]
      rw [c.ram, if_pos i]
    · have old := v.zero w r (z.resolve_right e)
      rw [← old]
      cases w with
      | plain q =>
        have : ¬ ((0x8000#16).toNat ≤ q.toNat ∧ q.toNat < (0xA000#16).toNat) := by
          simp only [Place.Real, BitVec.toNat_ofNat] at *; omega
        simp only [Mach.holds]
        rw [c.ram, if_neg this]
      | pic b q =>
        have : b ≠ s.vb := fun j => e ⟨q, by rw [j, vb]⟩
        simp only [Mach.holds, Mach.picOf, c.vb, c.pics, if_neg this]
      | work b q =>
        have : ¬ ((0x8000#16).toNat ≤ q.toNat ∧ q.toNat < (0xA000#16).toNat) := by
          simp only [Place.Real, InWork, BitVec.toNat_ofNat] at *; omega
        simp only [Mach.holds, Mach.workOf, c.wb, c.work]
        rw [c.ram, if_neg this]
  · intro q g
    have : ¬ ((0x8000#16).toNat ≤ q.toNat ∧ q.toNat < (0xA000#16).toNat) := by
      simp only [Sig, BitVec.toNat_ofNat] at *; omega
    rw [c.ram, if_neg this]
    exact v.sig q g

/-- Whether the bytes of the ROM have the shapes above -/
macro "rom" : tactic => `(tactic| decide +kernel)
macro "loop!" : term => `(⟨by rom, by rom, by rom, by rom, by rom, by rom, by rom, by rom⟩)

theorem LoopAt.at_ {p q : Word} (l : LoopAt p) (e : p = q) : LoopAt q := by
  subst e
  exact l

theorem Upto.at_ {m0 m : Mach} {Z : Place → Prop} {p q : Word} (u : Upto m0 Z p m) (e : p = q) : Upto m0 Z q m := by
  subst e
  exact u

theorem bank0 : BankAt 0x3618#16 1#8 0x70#8 := ⟨by rom, by rom⟩
theorem loop0 : LoopAt 0x3622#16 := loop!
theorem range0 : RangeAt 0x361C#16 0xD000#16 0xE000#16 := ⟨by rom, by rom, loop0.at_ (by decide)⟩
theorem bank1 : BankAt 0x362C#16 2#8 0x70#8 := ⟨by rom, by rom⟩
theorem loop1 : LoopAt 0x3636#16 := loop!
theorem range1 : RangeAt 0x3630#16 0xD000#16 0xE000#16 := ⟨by rom, by rom, loop1.at_ (by decide)⟩
theorem bank2 : BankAt 0x3640#16 3#8 0x70#8 := ⟨by rom, by rom⟩
theorem loop2 : LoopAt 0x364A#16 := loop!
theorem range2 : RangeAt 0x3644#16 0xD000#16 0xE000#16 := ⟨by rom, by rom, loop2.at_ (by decide)⟩
theorem bank3 : BankAt 0x3654#16 4#8 0x70#8 := ⟨by rom, by rom⟩
theorem loop3 : LoopAt 0x365E#16 := loop!
theorem range3 : RangeAt 0x3658#16 0xD000#16 0xE000#16 := ⟨by rom, by rom, loop3.at_ (by decide)⟩
theorem bank4 : BankAt 0x3668#16 5#8 0x70#8 := ⟨by rom, by rom⟩
theorem loop4 : LoopAt 0x3672#16 := loop!
theorem range4 : RangeAt 0x366C#16 0xD000#16 0xE000#16 := ⟨by rom, by rom, loop4.at_ (by decide)⟩
theorem bank5 : BankAt 0x367C#16 6#8 0x70#8 := ⟨by rom, by rom⟩
theorem loop5 : LoopAt 0x3686#16 := loop!
theorem range5 : RangeAt 0x3680#16 0xD000#16 0xE000#16 := ⟨by rom, by rom, loop5.at_ (by decide)⟩
theorem bank6 : BankAt 0x3690#16 7#8 0x70#8 := ⟨by rom, by rom⟩
theorem loop6 : LoopAt 0x369A#16 := loop!
theorem range6 : RangeAt 0x3694#16 0xD000#16 0xE000#16 := ⟨by rom, by rom, loop6.at_ (by decide)⟩
theorem bank7 : BankAt 0x36A4#16 1#8 0x4F#8 := ⟨by rom, by rom⟩
theorem loop7 : LoopAt 0x36AE#16 := loop!
theorem range7 : RangeAt 0x36A8#16 0x8000#16 0xA000#16 := ⟨by rom, by rom, loop7.at_ (by decide)⟩
theorem bank8 : BankAt 0x36B8#16 0#8 0x4F#8 := ⟨by rom, by rom⟩
theorem loop8 : LoopAt 0x36C2#16 := loop!
theorem range8 : RangeAt 0x36BC#16 0x8000#16 0xA000#16 := ⟨by rom, by rom, loop8.at_ (by decide)⟩
theorem loop9 : LoopAt 0x36D2#16 := loop!
theorem range9 : RangeAt 0x36CC#16 0xC000#16 0xCEC0#16 := ⟨by rom, by rom, loop9.at_ (by decide)⟩
theorem loop10 : LoopAt 0x36E2#16 := loop!
theorem range10 : RangeAt 0x36DC#16 0xCF00#16 0xD000#16 := ⟨by rom, by rom, loop10.at_ (by decide)⟩
theorem loop11 : LoopAt 0x36F2#16 := loop!
theorem range11 : RangeAt 0x36EC#16 0xFF80#16 0xFFFF#16 := ⟨by rom, by rom, loop11.at_ (by decide)⟩
theorem bankLast : BankAt 0x36FC#16 1#8 0x70#8 := ⟨by rom, by rom⟩
theorem tail : fetch 0x3700#16 = some (.ldP .bc 0#16) ∧ fetch 0x3703#16 = some (.ldP .de 0#16)
    ∧ fetch 0x3706#16 = some (.ldP .hl 0#16) ∧ fetch 0x3709#16 = some (.xor_ .a) ∧ fetch 0x370A#16 = some (.jp 0x33F0#16) := by rom

/-- What `wipe` leaves: 0 everywhere, but for the signature. -/
structure Wiped (m t : Mach) : Prop where
  at_ : t.cpu.pc = 0x33F0#16
  zero : ∀ x : Place, x.Real → (∀ q, x = .plain q → ¬ Sig q) → t.holds x = 0
  sig : ∀ q, Sig q → t.cpu.ram q = m.cpu.ram q
  regs : t.cpu.a = 0 ∧ t.cpu.b = 0 ∧ t.cpu.c = 0 ∧ t.cpu.d = 0 ∧ t.cpu.e = 0 ∧ t.cpu.h = 0 ∧ t.cpu.l = 0

/-- From any state at all, `wipe` ends, and leaves nothing but the signature. -/
theorem wipe_leaves_nothing (m : Mach) (p : m.cpu.pc = wipeAt) : Runs (Wiped m) m := by
  have start : Upto m (fun _ => False) 0x3618#16 m := ⟨p, fun _ _ f => f.elim, fun _ _ => rfl⟩
  obtain ⟨z3, z4, z5, z6, z7⟩ := tail
  refine (workRound start bank0 (by decide) range0 (by decide)).then fun _ u0 => ?_
  have v0 := u0.at_ (q := 0x362C#16) (by decide)
  refine (workRound v0 bank1 (by decide) range1 (by decide)).then fun _ u1 => ?_
  have v1 := u1.at_ (q := 0x3640#16) (by decide)
  refine (workRound v1 bank2 (by decide) range2 (by decide)).then fun _ u2 => ?_
  have v2 := u2.at_ (q := 0x3654#16) (by decide)
  refine (workRound v2 bank3 (by decide) range3 (by decide)).then fun _ u3 => ?_
  have v3 := u3.at_ (q := 0x3668#16) (by decide)
  refine (workRound v3 bank4 (by decide) range4 (by decide)).then fun _ u4 => ?_
  have v4 := u4.at_ (q := 0x367C#16) (by decide)
  refine (workRound v4 bank5 (by decide) range5 (by decide)).then fun _ u5 => ?_
  have v5 := u5.at_ (q := 0x3690#16) (by decide)
  refine (workRound v5 bank6 (by decide) range6 (by decide)).then fun _ u6 => ?_
  have v6 := u6.at_ (q := 0x36A4#16) (by decide)
  refine (picRound v6 bank7 (by decide) range7 (by decide)).then fun _ u7 => ?_
  have v7 := u7.at_ (q := 0x36B8#16) (by decide)
  refine (picRound v7 bank8 (by decide) range8 (by decide)).then fun _ u8 => ?_
  have v8 := u8.at_ (q := 0x36CC#16) (by decide)
  refine (plainRound v8 range9 (by decide) (by decide) ?_).then fun _ u9 => ?_
  · intro q; simp only [Sig, InWork, BitVec.toNat_ofNat]; omega
  have v9 := u9.at_ (q := 0x36DC#16) (by decide)
  refine (plainRound v9 range10 (by decide) (by decide) ?_).then fun _ u10 => ?_
  · intro q; simp only [Sig, InWork, BitVec.toNat_ofNat]; omega
  have v10 := u10.at_ (q := 0x36EC#16) (by decide)
  refine (plainRound v10 range11 (by decide) (by decide) ?_).then fun _ u11 => ?_
  · intro q; simp only [Sig, InWork, BitVec.toNat_ofNat]; omega
  have v11 := u11.at_ (q := 0x36FC#16) (by decide)
  refine (bankWork v11 bankLast (by decide)).then fun t ⟨u', _, _⟩ => ?_
  have u := u'.at_ (q := 0x3700#16) (by decide)
  obtain ⟨⟨a, b, c, d, e, h, l, fz, fn, fh, fc, sp, pc, ram⟩, work, pics, wb, vb⟩ := t
  have hp : pc = 0x3700#16 := u.pc
  subst hp
  refine Runs.go _ 0x3703#16 z3 (by pc) ?_
  simp only [exec, Mach.swap, Cpu.setPair]
  refine Runs.go _ 0x3706#16 z4 (by pc) ?_
  simp only [exec, Mach.swap, Cpu.setPair]
  refine Runs.go _ 0x3709#16 z5 (by pc) ?_
  simp only [exec, Mach.swap, Cpu.setPair]
  refine Runs.go _ 0x370A#16 z6 (by pc) ?_
  simp only [exec, Mach.swap, Cpu.get, BitVec.xor_self]
  refine Runs.go _ 0x370D#16 z7 (by pc) ?_
  simp only [exec, Mach.swap]
  have hi : highOf 0#16 = (0 : Byte) := by decide
  have lo : lowOf 0#16 = (0 : Byte) := by decide
  refine .now ⟨rfl, ?_, u.sig, ⟨rfl, hi, lo, hi, lo, hi, lo⟩⟩
  intro x r s
  have all := u.zero x r
  have keep : ∀ v : Byte, Mach.holds ⟨⟨a, b, c, d, e, h, l, fz, fn, fh, fc, sp, 0x3700#16, ram⟩, work, pics, wb, vb⟩ x = v →
      Mach.holds ⟨⟨0#8, highOf 0#16, lowOf 0#16, highOf 0#16, lowOf 0#16, highOf 0#16, lowOf 0#16, 0#8 == 0, false, false, false, sp,
        0x33F0#16, ram⟩, work, pics, wb, vb⟩ x = v := by
    intro v k; cases x <;> exact k
  refine keep 0 (all ?_)
  cases x with
  | plain q =>
    have n := s q rfl
    simp only [Place.Real, Sig] at r n
    rcases r with r | r
    · by_cases k : q.toNat < 0xCEC0
      · exact .inl (.inl (.inr ⟨q, rfl, r.1, k⟩))
      · exact .inl (.inr ⟨q, rfl, by simp only [BitVec.toNat_ofNat]; omega, r.2⟩)
    · exact .inr ⟨q, rfl, r.1, r.2⟩
  | work b q =>
    have : b = 1#8 ∨ b = 2#8 ∨ b = 3#8 ∨ b = 4#8 ∨ b = 5#8 ∨ b = 6#8 ∨ b = 7#8 := by
      have k := r.1
      have e : ∀ n : Nat, n < 256 → b.toNat = n → b = BitVec.ofNat 8 n := fun n l h => by
        apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat]; omega
      have : b.toNat = 1 ∨ b.toNat = 2 ∨ b.toNat = 3 ∨ b.toNat = 4 ∨ b.toNat = 5 ∨ b.toNat = 6 ∨ b.toNat = 7 := by omega
      rcases this with h | h | h | h | h | h | h <;> have := e _ (by omega) h <;> subst this <;> decide
    rcases this with h | h | h | h | h | h | h <;> subst h <;> simp
  | pic b q =>
    have : b = 0#8 ∨ b = 1#8 := by
      have k := r.1
      have : b.toNat = 0 ∨ b.toNat = 1 := by omega
      rcases this with h | h
      · exact .inl (BitVec.eq_of_toNat_eq h)
      · exact .inr (BitVec.eq_of_toNat_eq h)
    rcases this with h | h <;> subst h <;> simp

#print axioms wipe_leaves_nothing
