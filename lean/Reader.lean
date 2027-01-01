import Asm

/-! **The message reader**, as a Lean program. `lake exe emit` makes the bytes that are in the ROM from it, and nothing else writes them.
Everything in a message is checked before anything is shown: lengths, counts, account numbers, and that nothing follows the end.
It takes legacy and version 0 messages, and refuses what the runtime's own `sanitize` refuses. -/

namespace Reader

/-! Where its fields are in memory. The screens read them from there too, by the same names. -/
abbrev MLEN : Word := 0xC000
abbrev FAILSP : Word := 0xC002
abbrev VERSION : Word := 0xC004
abbrev NSIGN : Word := 0xC005
abbrev ROSIGN : Word := 0xC006
abbrev ROREST : Word := 0xC007
abbrev NKEYS : Word := 0xC008
abbrev KEYS : Word := 0xC009
abbrev HASHP : Word := 0xC00B
abbrev NIX : Word := 0xC00D
abbrev NLOOK : Word := 0xC00E
abbrev LOOKP : Word := 0xC00F
abbrev LOADW : Word := 0xC011
abbrev LOADR : Word := 0xC012
abbrev TOTAL : Word := 0xC013
abbrev IXT : Word := 0xC100
abbrev MSG : Word := 0xD000
def fields : List (String × Word) := [
  ("MLEN", MLEN), ("FAILSP", FAILSP), ("VERSION", VERSION), ("NSIGN", NSIGN), ("ROSIGN", ROSIGN), ("ROREST", ROREST), ("NKEYS", NKEYS), ("KEYS", KEYS), ("HASHP", HASHP), ("NIX", NIX), ("NLOOK", NLOOK), ("LOOKP", LOOKP), ("LOADW", LOADW), ("LOADR", LOADR), ("TOTAL", TOTAL), ("IXT", IXT), ("MSG", MSG)]

/-- Leaves `parse` from any depth. b says why. -/
def fail : List Line := [
  .label "fail",
    .i (.ldAAt FAILSP),
    .i (.ld .l .a),
    .i (.ldAAt (FAILSP + 1)),
    .i (.ld .h .a),
    .i .ldSpHl,
    .i (.ld .a .b),
    .i .scf,
    .i .ret]

/-- a = the next byte. Keeps the rest. -/
def getb : List Line := [
  .label "getb",
    .i (.ldhA 0x80),
    .i (.cp .l),
    .jr (some .nz) "getb.ok",
    .i (.ldhA 0x81),
    .i (.cp .h),
    .jr (some .nz) "getb.ok",
    .i (.ldN .b 1),
    .jr none "fail",
  .label "getb.ok",
    .i .ldHlInc,
    .i .ret]

/-- hl += bc, if that many bytes are left. -/
def skip : List Line := [
  .label "skip",
    .i .addHlBc,
    .jr (some .c) "skip.short",
    .i (.ldhA 0x80),
    .i (.sub .l),
    .i (.ldhA 0x81),
    .i (.sbc .h),
    .i (.retIf .nc),
  .label "skip.short",
    .i (.ldN .b 1),
    .jr none "fail"]

/-- bc = a length in Solana's one to three byte form. Only the shortest form is allowed. -/
def compact : List Line := [
  .label "compact",
    .call "getb",
    .i (.ld .c .a),
    .i (.ldN .b 0),
    .i (.bit7 .a),
    .i (.retIf .z),
    .call "getb",
    .i (.or_ .a),
    .jr (some .z) "compact.bad",
    .i (.push .af),
    .i (.andN 0x7f),
    .i (.srl .a),
    .i (.ld .b .a),
    .jr (some .c) "compact.odd",
    .i (.res7 .c),
  .label "compact.odd",
    .i (.pop .af),
    .i (.bit7 .a),
    .i (.retIf .z),
    .i (.push .bc),
    .call "getb",
    .i (.pop .bc),
    .i (.or_ .a),
    .jr (some .z) "compact.bad",
    .i (.cpN 4),
    .jr (some .nc) "compact.bad",
    .i .rrca,
    .i .rrca,
    .i (.or_ .b),
    .i (.ld .b .a),
    .i .ret,
  .label "compact.bad",
    .i (.ldN .b 2),
    .jr none "fail"]

/-- bc = NKEYS * 32 -/
def times32 : List Line := [
  .label "times32",
    .i (.ldAAt NKEYS),
    .i (.swap .a),
    .i (.ld .c .a),
    .i (.andN 0x0f),
    .i (.ld .b .a),
    .i (.ld .a .c),
    .i (.andN 0xf0),
    .i (.ld .c .a),
    .i (.sla .c),
    .i (.rl .b),
    .i .ret]

/-- a + bc, which must stay below 256. -/
def count : List Line := [
  .label "count",
    .i (.add .c),
    .jr (some .c) "count.no",
    .i (.ld .e .a),
    .i (.ld .a .b),
    .i (.or_ .a),
    .jr (some .nz) "count.no",
    .i (.ld .a .e),
    .i .ret,
  .label "count.no",
    .i (.ldN .b 7),
    .jp none "fail"]

/-- In: MSG and MLEN. Out: carry and a = why, or no carry and the fields filled in. -/
def parse : List Line := [
  .label "parse",
    .i (.ldSpAt FAILSP),
    -- a transaction with one signature has room for 1167 bytes, and one with none doesn't exist
    .i (.ldAAt MLEN),
    .i (.subN (lowOf 1168)),
    .i (.ldAAt (MLEN + 1)),
    .i (.sbcN (highOf 1168)),
    .i (.ldN .b 7),
    .jp (some .nc) "fail",
    .i (.ldP .hl MSG),
    .i (.ldAAt MLEN),
    .i (.add .l),
    .i (.ldhTo 0x80),
    .i (.ldAAt (MLEN + 1)),
    .i (.adc .h),
    .i (.ldhTo 0x81),
    .i (.xor_ .a),
    .i (.ldAtA VERSION),
    .i (.ldAtA NLOOK),
    .i (.ldAtA LOADW),
    .i (.ldAtA LOADR),
    .call "getb",
    .i (.bit7 .a),
    .jr (some .z) "parse.legacy",
    .i (.cpN 0x80),
    .i (.ldN .b 3),
    .jp (some .nz) "fail",
    .i (.ldN .a 1),
    .i (.ldAtA VERSION),
    .call "getb",
    .i (.bit7 .a),
    .i (.ldN .b 4),
    .jp (some .nz) "fail",
  .label "parse.legacy",
    .i (.ldAtA NSIGN),
    .call "getb",
    .i (.ldAtA ROSIGN),
    .call "getb",
    .i (.ldAtA ROREST),
    .call "compact",
    .i (.ld .a .b),
    .i (.or_ .a),
    .i (.ldN .b 7),
    .jp (some .nz) "fail",
    .i (.ld .a .c),
    .i (.ldAtA NKEYS),
    .i (.ld .a .l),
    .i (.ldAtA KEYS),
    .i (.ld .a .h),
    .i (.ldAtA (KEYS + 1)),
    -- The first signer pays, so it can't be read-only. Signers and the read-only rest must fit.
    .i (.ldAAt NSIGN),
    .i (.ld .c .a),
    .i (.ldAAt ROSIGN),
    .i (.cp .c),
    .i (.ldN .b 4),
    .jp (some .nc) "fail",
    .i (.ldAAt ROREST),
    .i (.add .c),
    .jp (some .c) "fail",
    .i (.ld .c .a),
    .i (.ldAAt NKEYS),
    .i (.cp .c),
    .jp (some .c) "fail",
    .call "times32",
    .call "skip",
    .i (.ld .a .l),
    .i (.ldAtA HASHP),
    .i (.ld .a .h),
    .i (.ldAtA (HASHP + 1)),
    .i (.ldP .bc 32),
    .call "skip",
    -- the instructions
    .call "compact",
    .i (.ld .a .b),
    .i (.or_ .a),
    .jr (some .nz) "parse.many",
    .i (.ld .a .c),
    .i (.cpN 65),
    .jr (some .nc) "parse.many",
    .i (.ldAtA NIX),
    .i (.ldP .de IXT),
    .i (.or_ .a),
    .jr (some .z) "parse.ixdone",
  .label "parse.ix",
    .i (.push .af),
    .i (.ld .a .l),
    .i .ldAtDe,
    .i (.incP .de),
    .i (.ld .a .h),
    .i .ldAtDe,
    .i (.incP .de),
    .i (.push .de),
    .call "getb",
    .call "compact",
    .call "skip",
    .call "compact",
    .call "skip",
    .i (.pop .de),
    .i (.pop .af),
    .i (.dec .a),
    .jr (some .nz) "parse.ix",
  .label "parse.ixdone",
    .i (.ldAAt VERSION),
    .i (.or_ .a),
    .jr (some .z) "parse.ended",
    -- version 0: accounts whose addresses are in a table on chain
    .call "compact",
    .i (.ld .a .b),
    .i (.or_ .a),
    .jr (some .nz) "parse.many",
    .i (.ld .a .c),
    .i (.ldAtA NLOOK),
    .i (.ld .a .l),
    .i (.ldAtA LOOKP),
    .i (.ld .a .h),
    .i (.ldAtA (LOOKP + 1)),
    .i (.ld .a .c),
    .i (.or_ .a),
    .jr (some .z) "parse.ended",
  .label "parse.look",
    .i (.push .af),
    .i (.ldP .bc 32),
    .call "skip",
    .call "compact",
    .i (.ldAAt LOADW),
    .i (.ld .d .c),
    .call "count",
    .i (.ldAtA LOADW),
    .call "skip",
    .call "compact",
    .i (.ld .a .c),
    .i (.or_ .d),
    .i (.ldN .a 9),
    .jr (some .z) "parse.failpop",
    .i (.ldAAt LOADR),
    .call "count",
    .i (.ldAtA LOADR),
    .call "skip",
    .i (.pop .af),
    .i (.dec .a),
    .jr (some .nz) "parse.look",
    .jr none "parse.ended",
  .label "parse.failpop",
    .i (.ld .b .a),
    .jp none "fail",
  .label "parse.many",
    .i (.ldN .b 7),
    .jp none "fail",
  .label "parse.ended",
    .i (.ldhA 0x80),
    .i (.cp .l),
    .jr (some .nz) "parse.extra",
    .i (.ldhA 0x81),
    .i (.cp .h),
    .jr (some .nz) "parse.extra",
    -- how many accounts there are in all, 256 at most
    .i (.ldAAt NKEYS),
    .i (.ld .l .a),
    .i (.ldN .h 0),
    .i (.ld .b .h),
    .i (.ldAAt LOADW),
    .i (.ld .c .a),
    .i .addHlBc,
    .i (.ldAAt LOADR),
    .i (.ld .c .a),
    .i .addHlBc,
    .i (.ld .a .l),
    .i (.ldAtA TOTAL),
    .i (.ld .a .h),
    .i (.ldAtA (TOTAL + 1)),
    .i (.or_ .a),
    .jr (some .z) "parse.fits",
    .i (.dec .a),
    .i (.or_ .l),
    .jr (some .nz) "parse.many",
  .label "parse.fits",
    -- every number that an instruction uses must be one of those
    .i (.ldAAt NIX),
    .i (.or_ .a),
    .i (.retIf .z),
    .i (.ldP .de IXT),
  .label "parse.check",
    .i (.push .af),
    .i .ldADe,
    .i (.ld .l .a),
    .i (.incP .de),
    .i .ldADe,
    .i (.ld .h .a),
    .i (.incP .de),
    .i (.push .de),
    .call "getb",
    .i (.ldN .b 6),
    .i (.or_ .a),
    .jp (some .z) "fail",
    .i (.ld .c .a),
    .i (.ldAAt NKEYS),
    .i (.dec .a),
    .i (.cp .c),
    .jp (some .c) "fail",
    .call "compact",
    .i (.ldAAt (TOTAL + 1)),
    .i (.or_ .a),
    .jr (some .nz) "parse.next",
    .i (.ldAAt TOTAL),
    .i (.ld .d .a),
  .label "parse.acc",
    .i (.ld .a .b),
    .i (.or_ .c),
    .jr (some .z) "parse.next",
    .i .ldHlInc,
    .i (.cp .d),
    .i (.decP .bc),
    .jr (some .c) "parse.acc",
    .i (.ldN .b 5),
    .jp none "fail",
  .label "parse.next",
    .i (.pop .de),
    .i (.pop .af),
    .i (.dec .a),
    .jr (some .nz) "parse.check",
    .i .ret,
  .label "parse.extra",
    .i (.ldN .b 8),
    .jp none "fail"]

/-- z if the b bytes at hl look like the form at de, which has two bytes for each: 0 and the byte that has to be there, or 1 for any. -/
def fits : List Line := [
  .label "fits",
    .i .ldADe,
    .i (.incP .de),
    .i (.or_ .a),
    .jr (some .nz) "fits.any",
    .i .ldADe,
    .i (.ld .c .a),
    .i .ldHlInc,
    .i (.cp .c),
    .i (.retIf .nz),
    .jr none "fits.next",
  .label "fits.any",
    .i .ldHlInc,
  .label "fits.next",
    .i (.incP .de),
    .i (.dec .b),
    .jr (some .nz) "fits",
    .i .ret]

def any (n : Nat) : List (Option Byte) := List.replicate n none
def these (b : List Byte) : List (Option Byte) := b.map some

/-- **What Squads keeps on chain for a proposal that sends SOL once and does nothing else**: 221 bytes. `any` is what may differ. -/
def sendForm : List (Option Byte) :=
  these [168, 250, 162, 100, 81, 14, 162, 207]          -- it says what a proposal does
  ++ any 32 ++ any 32 ++ any 8                          -- the multisig, who made it, its number
  ++ any 1 ++ any 1 ++ any 1 ++ these [0, 0, 0, 0]      -- where it is, which vault pays, no extra signers
  ++ these [1, 1, 1] ++ these [3, 0, 0, 0]              -- one signer, and three accounts:
  ++ any 32 ++ any 32 ++ these (List.replicate 32 0)    -- from, to, and the System program
  ++ these [1, 0, 0, 0] ++ these [2]                    -- one step, by the System program,
  ++ these [2, 0, 0, 0, 0, 1]                           -- with from and to,
  ++ these [12, 0, 0, 0, 2, 0, 0, 0] ++ any 8           -- and it is a transfer of so much
  ++ these [0, 0, 0, 0]                                 -- nothing from a table on chain

def formBytes : List Byte := sendForm.flatMap fun x => match x with | none => [1, 0] | some v => [0, v]
def form : List Line := [.label "sendform", .db formBytes]

/-- Sets the bytes from `from_` up to `to` to 0. It uses no stack, since the stack is part of what gets cleared. -/
def clear (name : String) (from_ to : Word) : List Line := [
    .i (.ldP .hl from_),
    .i (.ldP .de to),
  .label name,
    .i (.xor_ .a),
    .i .ldAtHlInc,
    .i (.ld .a .l),
    .i (.cp .e),
    .jr (some .nz) name,
    .i (.ld .a .h),
    .i (.cp .d),
    .jr (some .nz) name]

/-- Clears all memory but the signature, and every register. It doesn't come back: it goes on at $33F0, with an empty stack.
The screen must be off, or its memory can't be written. See Wipe.lean for the proof. -/
def wipe : List Line :=
  [.label "wipe"]
  ++ [1, 2, 3, 4, 5, 6, 7].flatMap (fun k : Nat => [.i (.ldN .a (BitVec.ofNat 8 k)), .i (.ldhTo 0x70)] ++ clear s!"wipe.work{k}" 0xD000 0xE000)
  ++ [1, 0].flatMap (fun k : Nat => [.i (.ldN .a (BitVec.ofNat 8 k)), .i (.ldhTo 0x4F)] ++ clear s!"wipe.picture{k}" 0x8000 0xA000)
  ++ clear "wipe.low" 0xC000 0xCEC0 ++ clear "wipe.mid" 0xCF00 0xD000 ++ clear "wipe.high" 0xFF80 0xFFFF
  ++ [.i (.ldN .a 1), .i (.ldhTo 0x70), .i (.ldP .bc 0), .i (.ldP .de 0), .i (.ldP .hl 0), .i (.xor_ .a), .i (.jp 0x33F0)]

def program : List Line :=
  fail ++ getb ++ skip ++ compact ++ times32 ++ count ++ parse ++ wipe ++ fits ++ form

end Reader
