; ---- what a transaction does, in words ----
; Inks: 0 white, 1 bar, 2 green, 3 red, 4 yellow, 5 grey, 6 purple

; Works out the text of every key once, since each takes 60 ms.
names:
  ld a, [KEYS]
  ld l, a
  ld a, [KEYS + 1]
  ld h, a
  ld de, KEY58
  ld a, [NKEYS]
  or a
  ret z
.key:
  push af
  push hl
  push de
  call key58
  pop hl
  ld bc, 45
  add hl, bc
  ld d, h
  ld e, l
  pop hl
  ld bc, 32
  add hl, bc
  pop af
  dec a
  jr nz, .key
  ret

; hl = the 32 bytes of account a, which must be below NKEYS
keyat:
  ld l, a
  ld h, 0
  add hl, hl
  add hl, hl
  add hl, hl
  add hl, hl
  add hl, hl
  ld a, [KEYS]
  add a, l
  ld l, a
  ld a, [KEYS + 1]
  adc a, h
  ld h, a
  ret

; no carry if the 32 bytes at hl and de are the same
same32:
  ld b, 32
.byte:
  ld a, [de]
  cp [hl]
  jr nz, .no
  inc hl
  inc de
  dec b
  jr nz, .byte
  or a
  ret
.no:
  scf
  ret

; a = which known address is at hl: its place in KNOWN from 1 on, or 0
known:
  ld de, KNOWN
  ld c, 1
.try:
  push hl
  push de
  call same32
  pop de
  pop hl
  ld a, c
  ret nc
  ld a, e
  add a, 32
  ld e, a
  jr nc, .same
  inc d
.same:
  inc c
  ld a, c
  cp KNOWNS + 1
  jr nz, .try
  xor a
  ret

; Prints the known address number a in words.
nameof:
  dec a
  add a, a
  ld hl, KNOWNAME
  add a, l
  ld l, a
  jr nc, .same
  inc h
.same:
  ld a, [hl+]
  ld h, [hl]
  ld l, a
  jp puts

; Prints the address at hl, on its own rows: what we call it, then all of it.
address:
  push hl
  call nl
  ldh a, [INK]
  ld [WASINK], a
  ld de, PUBKEY
  call same32
  pop hl
  push hl
  jr c, .other
  ld a, 2
  ldh [INK], a
  ld hl, TYOU
  call puts
  jr .named
.other:
  call known
  or a
  jr z, .named
  push af
  ld a, 6
  ldh [INK], a
  pop af
  call nameof
  call nl
.named:
  xor a
  ldh [INK], a
  pop hl
  ld a, [READY + 1]
  or a
  jr nz, .ready
  ld de, ONE58
  call key58
  ld hl, ONE58
  jr .print
.ready:
  ld h, a
  ld a, [READY]
  ld l, a
.print:
  call puts
  xor a
  ld [READY + 1], a
  call nl
  ld a, [WASINK]
  ldh [INK], a
  ret

; Prints account number a of the message.
account:
  ld b, a
  ld a, [NKEYS]
  dec a
  cp b
  ld a, b
  jr c, .table
  ; its text is ready, at KEY58 + 45 * a
  push af
  ld hl, KEY58
  ld de, 45
  or a
  jr z, .first
.step:
  add hl, de
  dec a
  jr nz, .step
.first:
  ld a, l
  ld [READY], a
  ld a, h
  ld [READY + 1], a
  pop af
  call keyat
  jp address
.table:
  push af
  ld hl, TTABLE
  call puts
  pop af
  call small
  jp nl

; a = the number of this instruction's account a
accn:
  ld hl, ACCP
  add a, [hl]
  inc hl
  ld h, [hl]
  ld l, a
  jr nc, .same
  inc h
.same:
  ld a, [hl]
  ret

; de = NIX's entry for instruction a. Fills in PROG, ACCP, ACCN, DATP and DATN.
open:
  add a, a
  ld hl, IXT
  add a, l
  ld l, a
  ld a, [hl+]
  ld h, [hl]
  ld l, a
  ld a, [hl+]
  ld [PROG], a
  call compact
  ld a, c
  ld [ACCN], a
  ld a, b
  ld [ACCN + 1], a
  ld a, l
  ld [ACCP], a
  ld a, h
  ld [ACCP + 1], a
  add hl, bc
  call compact
  ld a, c
  ld [DATN], a
  ld a, b
  ld [DATN + 1], a
  ld a, l
  ld [DATP], a
  ld a, h
  ld [DATP + 1], a
  ret

data:
  ld a, [DATP]
  ld l, a
  ld a, [DATP + 1]
  ld h, a
  ret

; z if this instruction has c bytes of data and at least b accounts
shape:
  ld a, [DATN + 1]
  or a
  ret nz
  ld a, [DATN]
  cp c
  ret nz
  ld a, [ACCN + 1]
  or a
  jr nz, .yes
  ld a, [ACCN]
  cp b
  jr nc, .yes
  or 1                      ; too few
  ret
.yes:
  xor a
  ret

; "label", then account a of this instruction. hl = the label
field:
  push af
  ld a, 5
  ldh [INK], a
  call puts
  pop af
  call accn
  jp account

; Prints instruction IXNOW.
instruction:
  ld a, [IXNOW]
  call open
  ld a, [PROG]
  call keyat
  call known
  ld [KNOWNOW], a
  cp 1
  jp z, system
  cp 2
  jp z, tokens
  cp 3
  jp z, tokens
  cp 4
  jp z, associated
  cp 5
  jp z, budget
  cp 6
  jp z, memo
  cp 8
  jp z, squads
  cp 9
  jp z, check
unknown:
  ld hl, TUNKNOWN
  call puts
; Everything there is, whatever was understood above.
everything:
  ld hl, TPROGRAM
  call puts
  ld a, [PROG]
  call account
  ld a, [ACCN]
  ld c, a
  ld a, [ACCN + 1]
  ld b, a
  or c
  jr z, .data
  ld hl, TACCOUNTS
  call puts
  ld a, [ACCP]
  ld l, a
  ld a, [ACCP + 1]
  ld h, a
.acc:
  ld a, [hl+]
  push hl
  push bc
  push af
  call rights
  pop af
  call account
  pop bc
  pop hl
  dec bc
  ld a, b
  or c
  jr nz, .acc
.data:
  ld a, [DATN]
  ld c, a
  ld a, [DATN + 1]
  ld b, a
  or c
  ld hl, TNODATA
  jp z, puts
  ld hl, TDATA
  call puts
  call data
.byte:
  ld a, [hl+]
  call hex
  dec bc
  ld a, b
  or c
  jr nz, .byte
  jp nl

; Prints what the callee may do with account a: "signs, can change".
rights:
  ld b, a
  ld hl, TREADS
  ld a, [NSIGN]
  dec a
  cp b
  jr c, .unsigned
  ; signers: the last ROSIGN of them are read-only
  ld a, [ROSIGN]
  ld c, a
  ld a, [NSIGN]
  sub c
  dec a
  cp b
  ld hl, TSIGNS
  jp c, puts
  ld hl, TBOTH
  jp puts
.unsigned:
  ld a, [NKEYS]
  dec a
  cp b
  jr c, .loaded
  ld a, [ROREST]
  ld c, a
  ld a, [NKEYS]
  sub c
  dec a
  cp b
  jp c, puts
  ld hl, TWRITES
  jp puts
.loaded:
  ; from a table: first all that can change, then the rest
  ld a, [NKEYS]
  ld c, a
  ld a, b
  sub c
  ld c, a
  ld a, [LOADW]
  or a
  jp z, puts
  dec a
  cp c
  jp c, puts
  ld hl, TWRITES
  jp puts

; ---- the System program ----
system:
  call data
  ld a, [DATN + 1]
  or a
  jp nz, unknown
  ld a, [DATN]
  cp 4
  jp c, unknown
  inc hl
  ld a, [hl+]
  or [hl]
  inc hl
  or [hl]
  jp nz, unknown
  call data
  ld a, [hl]
  or a
  jr z, .create
  cp 2
  jr z, .transfer
  cp 4
  jp z, .nonce
  jp unknown
.transfer:
  ld bc, $020c
  call shape
  jp nz, unknown
  ld hl, TSEND
  call puts
  ld de, 4
  call sol
  ld hl, TFROM
  xor a
  call field
  ld hl, TTO
  ld a, 1
  call field
  jp everything
.create:
  ld bc, $0234
  call shape
  jp nz, unknown
  ld hl, TCREATE
  call puts
  ld de, 4
  call sol
  ld hl, TPAIDBY
  xor a
  call field
  ld hl, TNEW
  ld a, 1
  call field
  ld hl, TOWNER
  call puts
  call data
  ld de, 20
  add hl, de
  call address
  jp everything
.nonce:
  ld bc, $0304
  call shape
  jp nz, unknown
  ld hl, TNONCE
  call puts
  ld hl, TNEW
  xor a
  call field
  jp everything

; Prints the lamports at DATP + de as SOL.
sol:
  call data
  add hl, de
  ld bc, $0908
  call number
  ld hl, TSOL
  jp puts

; ---- the two token programs ----
tokens:
  call data
  ld a, [DATN]
  ld b, a
  ld a, [DATN + 1]
  or b
  jp z, unknown
  ld a, [hl]
  cp 12
  jr z, .checked
  cp 3
  jp z, .plain
  cp 4
  jp z, .approve
  cp 5
  jp z, .revoke
  cp 6
  jp z, .authority
  cp 8
  jp z, .burn
  cp 9
  jp z, .close
  jp unknown
.checked:
  ld bc, $040a
  call shape
  jp nz, unknown
  ld hl, TTOKENS
  call puts
  call data
  ld de, 9
  add hl, de
  ld b, [hl]
  ld a, b
  cp 20
  jp nc, unknown
  ld de, 0 - 8
  add hl, de
  ld c, 8
  call number
  call nl
  ld hl, TOFCOIN
  ld a, 1
  call field
  ld hl, TFROMT
  xor a
  call field
  ld hl, TTOT
  ld a, 2
  call field
  ld hl, TSIGNER
  ld a, 3
  call field
  jp everything
.plain:
  ld bc, $0309
  call shape
  jp nz, unknown
  ld hl, TTOKENS
  call puts
  call raw
  ld hl, TNOCOIN
  call puts
  ld hl, TFROMT
  xor a
  call field
  ld hl, TTOT
  ld a, 1
  call field
  ld hl, TSIGNER
  ld a, 2
  call field
  jp everything
.approve:
  ld bc, $0309
  call shape
  jp nz, unknown
  ld hl, TAPPROVE
  call puts
  call raw
  ld hl, TWHO
  ld a, 1
  call field
  ld hl, TFROMT
  xor a
  call field
  jp everything
.revoke:
  ld bc, $0201
  call shape
  jp nz, unknown
  ld hl, TREVOKE
  call puts
  ld hl, TFROMT
  xor a
  call field
  jp everything
.burn:
  ld bc, $0309
  call shape
  jp nz, unknown
  ld hl, TBURN
  call puts
  call raw
  ld hl, TOFCOIN
  ld a, 1
  call field
  ld hl, TFROMT
  xor a
  call field
  jp everything
.close:
  ld bc, $0301
  call shape
  jp nz, unknown
  ld hl, TCLOSE
  call puts
  ld hl, TFROMT
  xor a
  call field
  ld hl, TITSSOL
  ld a, 1
  call field
  jp everything
; SetAuthority: which kind, then 1 and the new one, or 0 for nobody
.authority:
  call data
  inc hl
  ld a, [hl+]
  ld d, a
  ld a, [hl]
  ld bc, $0223
  or a
  jr nz, .new
  ld c, 3
.new:
  cp 2
  jp nc, unknown
  push de
  call shape
  pop de
  jp nz, unknown
  ld a, d
  cp 4
  jp nc, unknown
  push de
  ld hl, TGIVES
  call puts
  pop de
  ld a, d
  add a, a
  ld hl, KINDS
  add a, l
  ld l, a
  jr nc, .kind
  inc h
.kind:
  ld a, [hl+]
  ld h, [hl]
  ld l, a
  call puts
  ld hl, TFROMT
  xor a
  call field
  ld hl, TNEWOWNER
  call puts
  call data
  inc hl
  inc hl
  ld a, [hl+]
  or a
  jr z, .nobody
  call address
  jp everything
.nobody:
  ld hl, TNOBODY
  call puts
  jp everything

; Prints the amount after the first byte of the data as it is. The message doesn't say where its point goes.
raw:
  call data
  inc hl
  ld bc, $0008
  call number
  ld hl, TRAW
  jp puts

; ---- the smaller ones ----
associated:
  ld a, [DATN + 1]
  or a
  jp nz, unknown
  ld a, [DATN]
  or a
  jr z, .create
  cp 1
  jp nz, unknown
  call data
  ld a, [hl]
  cp 2
  jp nc, unknown
.create:
  ld a, [DATN]
  ld c, a
  ld b, 4
  call shape
  jp nz, unknown
  ld hl, TOPEN
  call puts
  ld hl, TFOR
  ld a, 2
  call field
  ld hl, TOFCOIN
  ld a, 3
  call field
  jp everything

budget:
  call data
  ld a, [hl]
  cp 2
  jr z, .limit
  cp 3
  jr z, .price
  jp unknown
.limit:
  ld bc, $0005
  call shape
  jp nz, unknown
  ld hl, TLIMIT
  call puts
  call data
  inc hl
  ld bc, $0004
  call number
  call nl
  jp everything
.price:
  ld bc, $0009
  call shape
  jp nz, unknown
  ld hl, TPRICE
  call puts
  call data
  inc hl
  ld bc, $0608
  call number
  ld hl, TEACH
  call puts
  jp everything

memo:
  ld hl, TMEMO
  call puts
  ld a, [DATN]
  ld c, a
  ld a, [DATN + 1]
  ld b, a
  or c
  jp z, everything
  call data
.letter:
  ld a, [hl+]
  call putc
  dec bc
  ld a, b
  or c
  jr nz, .letter
  call nl
  jp everything

; ---- the first page ----
overview:
  ld hl, TOVER
  call puts
  ld a, [NIX]
  call small
  ld hl, TSTEPS
  call puts
  ld a, [NIX]
  or a
  jr z, .pay
  ld b, 0
.step:
  push bc
  ld a, b
  ld [IXNOW], a
  inc a
  call small
  ld a, ' '
  call putc
  ld a, [IXNOW]
  call open
  ld a, [PROG]
  call keyat
  call known
  or a
  jr z, .strange
  push af
  ld a, 6
  ldh [INK], a
  pop af
  call nameof
  jr .stepped
.strange:
  ld hl, TSTRANGE
  call puts
.stepped:
  xor a
  ldh [INK], a
  call nl
  pop bc
  inc b
  ld a, [NIX]
  cp b
  jr nz, .step
.pay:
  ld hl, TPAYER
  call puts
  xor a
  call account
  ld hl, TSIGNERS
  call puts
  ld a, [NSIGN]
  call small
  ld hl, TKEYS
  call puts
  ld a, [NKEYS]
  call small
  call nl
  ld a, [NLOOK]
  or a
  jr z, .hash
  ld hl, TLOOK
  call puts
.hash:
  ld hl, THASH
  call puts
  ld a, [HASHP]
  ld l, a
  ld a, [HASHP + 1]
  ld h, a
  jp address

; Prints hl, if this key is one that the transaction wants a signature from. If not, it says so and leaves `signpage` no way to sign.
ready:
  push hl
  ld a, [NSIGN]
.key:
  dec a
  push af
  call keyat
  ld de, PUBKEY
  call same32
  jr nc, .yes
  pop af
  or a
  jr nz, .key
  pop hl
  pop hl                    ; not back to the caller
  ld hl, TNOTME
  call puts
  xor a
  jp signpage.shown
.yes:
  pop af
  pop hl
  jp puts

; ---- words ----
TNOTME: db 4, "It doesn't ask for", 10, "your signature.", 10, 1, "There's nothing to", 10, "sign here.", 0
TYOU: db "YOUR KEY", 10, 0
TTABLE: db 4, "Not in here, from an", "on-chain table: ", 1, "#", 0
TUNKNOWN: db 4, "I can't read this", 10, "one. Don't sign it", 10, "unless you can.", 10, 10, 0
TPROGRAM: db 6, "-- all of it --", 10, "Program", 10, 0
TACCOUNTS: db 0 + 6, "Accounts", 10, 0
TDATA: db 6, "Data", 10, 1, 0
TNODATA: db 6, "No data", 10, 0
TREADS: db 6, "only read", 10, 0
TWRITES: db 5, "can change", 10, 0
TSIGNS: db 3, "signs, only read", 10, 0
TBOTH: db 3, "signs", 5, ", can change", 10, 0
TSEND: db 3, "SEND ", 1, 0
TSOL: db " SOL", 10, 0
TFROM: db "From", 10, 0
TTO: db "To", 10, 0
TCREATE: db 3, "NEW ACCOUNT with", 10, 1, 0
TPAIDBY: db "Paid by", 10, 0
TNEW: db "Account", 10, 0
TOWNER: db 6, "Its owner", 10, 0
TNONCE: db 3, "USE UP A NONCE", 10, 0
TTOKENS: db 3, "SEND TOKENS", 10, 1, 0
TNOCOIN: db 5, "It doesn't say of", 10, "which coin.", 10, 0
TRAW: db 10, 6, "in its smallest unit", 0
TOFCOIN: db "Coin", 10, 0
TFROMT: db "Token account", 10, 0
TTOT: db "To token account", 10, 0
TSIGNER: db "Allowed by", 10, 0
TAPPROVE: db 4, "LETS SOMEONE TAKE", 10, "YOUR TOKENS, up to", 10, 1, 0
TWHO: db "Who", 10, 0
TREVOKE: db 3, "NOBODY ELSE MAY TAKE", "YOUR TOKENS NOW", 10, 0
TBURN: db 4, "DESTROYS TOKENS", 10, 1, 0
TCLOSE: db 3, "CLOSE AN ACCOUNT", 10, 0
TITSSOL: db "Its SOL goes to", 10, 0
TGIVES: db 4, "GIVES AWAY", 10, 0
TKMINT: db "THE RIGHT TO MAKE", 10, "MORE OF A COIN", 10, 0
TKFREEZE: db "THE RIGHT TO FREEZE", 10, 0
TKOWNER: db "YOUR TOKEN ACCOUNT,", 10, "with all in it", 10, 0
TKCLOSE: db "THE RIGHT TO CLOSE", 10, "AN ACCOUNT", 10, 0
KINDS: dw TKMINT, TKFREEZE, TKOWNER, TKCLOSE
TNEWOWNER: db 4, "New owner", 10, 0
TNOBODY: db 1, "nobody, for good", 10, 0
TOPEN: db 3, "OPEN A TOKEN ACCOUNT", 0
TFOR: db "For", 10, 0
TLIMIT: db 3, "MOST WORK IT MAY DO", 10, 1, 0
TPRICE: db 3, "TIP FOR SPEED", 10, 1, 0
TEACH: db 10, 6, "lamports per unit", 10, 0
TMEMO: db 3, "A NOTE", 10, 1, 0
TOVER: db 3, "Steps: ", 0
TSTEPS: db 10, 1, 0
TSTRANGE: db 4, "? unknown", 0
TPAYER: db 10, 6, "Paid by", 10, 0
TSIGNERS: db 6, "Signers ", 1, 0
TKEYS: db 6, "  Keys ", 1, 0
TLOOK: db 5, "Some accounts are in", "a table on chain.", 10, "I can't see those.", 10, 0
THASH: db 6, "Blockhash or nonce", 10, 0
LETTERS: db "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
