; ---- Ed25519 (RFC 8032) ----
; Numbers are 32 bytes, lowest first. What depends on the secret takes the same path every time: no branch and no
; loop length depends on it. This CPU has no cache, so where a table is read doesn't show in the time either.

SHAH = $CD00                ; the hash so far: 8 words of 8 bytes, lowest byte first
SHAV = $CD40                ; the 8 working words
SHAW = $CD80                ; the last 16 words of the schedule, or the block that is filling
T1 = $CE00
T2 = $CE08
T3 = $CE10
FILL = $CE18                ; bytes in the block
TOTALB = $CE19              ; bytes in all, 2 of them
ROUND = $CE1B
HSRC = $CE1C
SECRET = $CE20              ; the clamped scalar, then the prefix
RSCAL = $CE60
KSCAL = $CE80
SCAL = $CEA0
SIG = $CEC0                 ; the 64 bytes of the signature
WIDE = $CCB0                ; 64 bytes to reduce
STEP = $CCF0
BITS = $CCF2
DIG = $CF00                 ; 64 signed digits

; SHA-512 -------------------------------------------------------------------

shastart:
  ld hl, SHAINIT
  ld de, SHAH
  ld b, 64
  call copy
  xor a
  ld [FILL], a
  ld [TOTALB], a
  ld [TOTALB + 1], a
  ret

; Adds the bc bytes at hl.
shaadd:
  ld a, b
  or c
  ret z
  ld a, [hl+]
  push hl
  push bc
  call shabyte
  ld hl, TOTALB
  inc [hl]
  jr nz, .low
  inc hl
  inc [hl]
.low:
  pop bc
  pop hl
  dec bc
  jr shaadd

; Puts byte a in the block. Words are kept lowest byte first, so byte i goes to i ^ 7.
shabyte:
  ld c, a
  ld a, [FILL]
  xor 7
  add a, lo(SHAW)
  ld l, a
  ld h, hi(SHAW)
  ld [hl], c
  ld hl, FILL
  inc [hl]
  bit 7, [hl]
  ret z
  ld [hl], 0
  jp shablock

; Ends it, and writes the 64 bytes to de.
shaend:
  push de
  ld a, $80
  call shabyte
.pad:
  ld a, [FILL]
  cp 112                    ; the length takes the last 16 bytes of a block
  jr z, .long
  xor a
  call shabyte
  jr .pad
.long:
  xor a
  call shabyte
  ld a, [FILL]
  cp 126                    ; and only its last 2 can be more than 0 here
  jr nz, .long
  ld a, [TOTALB]
  ld l, a
  ld a, [TOTALB + 1]
  ld h, a
  add hl, hl
  add hl, hl
  add hl, hl
  push hl
  ld a, h
  call shabyte
  pop hl
  ld a, l
  call shabyte
  pop de
  ld c, 0
.out:
  ld a, c
  xor 7
  add a, lo(SHAH)
  ld l, a
  ld h, hi(SHAH)
  ld a, [hl]
  ld [de], a
  inc de
  inc c
  ld a, c
  cp 64
  jr nz, .out
  ret

; [de] += [hl], 8 bytes. Both move on.
add64:
  or a
  ld b, 8
.byte:
  ld a, [de]
  adc a, [hl]
  ld [de], a
  inc de
  inc hl
  dec b
  jr nz, .byte
  ret

copy8:
  ld b, 8
  jp copy

; T2 = the word at hl, turned right by c bytes (its highest byte wraps round)
turn:
  ld b, 8
  ld a, l
  and $f8
  ld e, a                   ; words are at multiples of 8
.byte:
  ld a, c
  and 7
  add a, e
  ld l, a
  ld a, [hl]
  push hl
  push af
  ld a, 8
  sub b
  add a, lo(T2)
  ld l, a
  ld h, hi(T2)
  pop af
  ld [hl], a
  pop hl
  inc c
  dec b
  jr nz, .byte
  ret

; T2 turned right by b bits
right:
  ld hl, T2
  ld a, [hl]
  rrca                      ; the lowest bit comes back on top
  ld hl, T2 + 7
  ld c, 8
.byte:
  ld a, [hl]
  rra
  ld [hl-], a
  dec c
  jr nz, .byte
  dec b
  jr nz, right
  ret

; T2 turned left by b bits
left:
  ld a, [T2 + 7]
  rlca
  ld hl, T2
  ld c, 8
.byte:
  ld a, [hl]
  rla
  ld [hl+], a
  dec c
  jr nz, .byte
  dec b
  jr nz, left
  ret

; T3 ^= T2
mix:
  ld hl, T2
  ld de, T3
  ld b, 8
.byte:
  ld a, [de]
  xor [hl]
  ld [de], a
  inc de
  inc hl
  dec b
  jr nz, .byte
  ret

clear3:
  xor a
  ld hl, T3
  ld b, 8
.byte:
  ld [hl+], a
  dec b
  jr nz, .byte
  ret

; hl = working word c (0 is a, 7 is h) in this round
word:
  ld a, [ROUND]
  cpl
  inc a
  add a, c
  and 7
  add a, a
  add a, a
  add a, a
  add a, lo(SHAV)
  ld l, a
  ld h, hi(SHAV)
  ret

; hl = word c of the schedule, counted from this round
sched:
  ld a, [ROUND]
  add a, c
  and 15
  add a, a
  add a, a
  add a, a
  add a, lo(SHAW)
  ld l, a
  ld h, hi(SHAW)
  ret

shablock:
  ld hl, SHAH
  ld de, SHAV
  ld b, 64
  call copy
  xor a
  ld [ROUND], a
.round:
  ; T1 = h + S1(e) + ch(e, f, g) + K + W
  ld c, 7
  call word
  ld de, T1
  call copy8
  call clear3
  ld c, 4
  call word
  push hl
  ld c, 2                   ; 14 = 16 - 2
  call turn
  ld b, 2
  call left
  call mix
  pop hl
  push hl
  ld c, 2                   ; 18
  call turn
  ld b, 2
  call right
  call mix
  pop hl
  ld c, 5                   ; 41
  call turn
  ld b, 1
  call right
  call mix
  ld hl, T3
  ld de, T1
  call add64
  ; ch = g ^ (e & (f ^ g))
  ld c, 6
  call word
  ld de, T3
  call copy8
  ld c, 5
  call word
  ld de, T3
  call xor8
  ld c, 4
  call word
  ld de, T3
  call and8
  ld c, 6
  call word
  ld de, T3
  call xor8
  ld hl, T3
  ld de, T1
  call add64
  ld a, [ROUND]
  ld l, a
  ld h, 0
  add hl, hl
  add hl, hl
  add hl, hl
  ld de, SHAK
  add hl, de
  ld de, T1
  call add64
  ld a, [ROUND]
  cp 16
  call nc, extend
  ld c, 0
  call sched
  ld de, T1
  call add64
  ; d += T1
  ld c, 3
  call word
  ld d, h
  ld e, l
  ld hl, T1
  call add64
  ; h = T1 + S0(a) + maj(a, b, c), which is the next round's a
  call clear3
  ld c, 0
  call word
  push hl
  ld c, 4                   ; 28 = 32 - 4
  call turn
  ld b, 4
  call left
  call mix
  pop hl
  push hl
  ld c, 4                   ; 34
  call turn
  ld b, 2
  call right
  call mix
  pop hl
  ld c, 5                   ; 39 = 40 - 1
  call turn
  ld b, 1
  call left
  call mix
  ld hl, T3
  ld de, T1
  call add64
  ; maj = (a & b) ^ (c & (a ^ b))
  ld c, 0
  call word
  ld de, T3
  call copy8
  ld c, 1
  call word
  ld de, T3
  call xor8
  ld c, 2
  call word
  ld de, T3
  call and8
  ld hl, T3
  ld de, T1
  call add64
  ld c, 0
  call word
  ld de, T3
  call copy8
  ld c, 1
  call word
  ld de, T3
  call and8
  ld hl, T3
  ld de, T1
  call add64
  ld c, 7
  call word
  ld d, h
  ld e, l
  ld hl, T1
  call copy8
  ld hl, ROUND
  inc [hl]
  ld a, [hl]
  cp 80
  jp nz, .round
  ; 80 is a multiple of 8, so the words are back in their places
  ld de, SHAH
  ld hl, SHAV
  ld c, 8
.sum:
  push bc
  call add64
  pop bc
  dec c
  jr nz, .sum
  ret

xor8:
  ld b, 8
.byte:
  ld a, [de]
  xor [hl]
  ld [de], a
  inc de
  inc hl
  dec b
  jr nz, .byte
  ret
and8:
  ld b, 8
.byte:
  ld a, [de]
  and [hl]
  ld [de], a
  inc de
  inc hl
  dec b
  jr nz, .byte
  ret

; The schedule's next word: w[0] += s0(w[1]) + w[9] + s1(w[14])
extend:
  call clear3
  ld c, 1
  call sched
  push hl
  ld c, 0                   ; 1
  call turn
  ld b, 1
  call right
  call mix
  pop hl
  push hl
  ld c, 1                   ; 8
  call turn
  call mix
  pop hl
  ld c, 1                   ; 7 = 8 - 1, without what wraps round
  call turn
  ld b, 1
  call left
  ld a, [T2 + 7]
  and $01
  ld [T2 + 7], a
  call mix
  call .add
  ld c, 9
  call sched
  push hl
  ld c, 0
  call sched
  ld d, h
  ld e, l
  pop hl
  call add64
  call clear3
  ld c, 14
  call sched
  push hl
  ld c, 2                   ; 19
  call turn
  ld b, 3
  call right
  call mix
  pop hl
  push hl
  ld c, 0                   ; 61 = 64 - 3
  call turn
  ld b, 3
  call left
  call mix
  pop hl
  ld c, 1                   ; 6 = 8 - 2, without what wraps round
  call turn
  ld b, 2
  call left
  ld a, [T2 + 7]
  and $03
  ld [T2 + 7], a
  call mix
.add:
  ld c, 0
  call sched
  ld d, h
  ld e, l
  ld hl, T3
  jp add64

; numbers modulo L ----------------------------------------------------------

; [hl] = 2 * [hl] + the carry, 32 bytes. Then takes L off if that leaves 0 or more.
double:
  push hl
  ld b, 32
.byte:
  rl [hl]
  inc hl
  dec b
  jr nz, .byte
  pop hl
; [hl] -= L if [hl] >= L
lessl:
  push hl
  ld de, ORDER
  ld b, 32
  or a
.try:
  ld a, [de]
  ld c, a
  ld a, [hl+]
  sbc a, c
  inc de
  dec b
  jr nz, .try
  sbc a, a                  ; $ff if L is more
  cpl
  ld c, a                   ; $ff if L comes off
  pop hl
  ld de, ORDER
  ld b, 32
  or a
.take:
  push bc
  ld a, [de]
  ld b, a
  ld a, 0
  rla                       ; keeps the borrow
  push af
  ld a, b
  and c
  ld b, a
  pop af
  rra
  ld a, [hl]
  sbc a, b
  ld [hl+], a
  inc de
  pop bc
  dec b
  jr nz, .take
  ret

; The 32 bytes at de = the 64 at WIDE, modulo L
reduce:
  push de
  ld h, d
  ld l, e
  ld b, 32
  xor a
.zero:
  ld [hl+], a
  dec b
  jr nz, .zero
  ld bc, $0200
.bit:
  push bc
  ld hl, WIDE
  ld b, 64
  or a
.shift:
  rl [hl]
  inc hl
  dec b
  jr nz, .shift
  pop bc
  pop hl
  push hl
  push bc
  call double
  pop bc
  dec bc
  ld a, b
  or c
  jr nz, .bit
  pop de
  ret

; SIG's second half = RSCAL + KSCAL * SECRET modulo L, from KSCAL's highest bit down
combine:
  ld hl, SCAL
  ld b, 32
  xor a
.zero:
  ld [hl+], a
  dec b
  jr nz, .zero
  ld c, 0                   ; 256 bits
.bit:
  push bc
  ld hl, SCAL
  or a
  call double
  ld hl, KSCAL
  ld b, 32
  or a
.shift:
  rl [hl]
  inc hl
  dec b
  jr nz, .shift
  sbc a, a
  ld c, a                   ; k is public. The mask keeps one path anyway
  ld de, SECRET
  call addmask
  pop bc
  dec c
  jr nz, .bit
  ld c, $ff
  ld de, RSCAL
  call addmask
  ld hl, SCAL
  ld de, SIG + 32
  ld b, 32
  jp copy

; SCAL += [de] & c, modulo L. The clamped secret is above L, so it is reduced before.
addmask:
  ld hl, SCAL
  ld b, 32
  or a
.byte:
  push bc
  ld a, [de]
  ld b, a
  ld a, 0
  rla
  push af
  ld a, b
  and c
  ld b, a
  pop af
  rra
  ld a, [hl]
  adc a, b
  ld [hl+], a
  inc de
  pop bc
  dec b
  jr nz, .byte
  ld hl, SCAL
  jp lessl

; numbers modulo 2^255 - 19 -------------------------------------------------
; They live in slots of 32 bytes in memory bank 2, and may be anything below 2^256.

; Runs the steps at hl: op, to, from, from. Op 0 ends. 1 multiplies, 2 adds, 3 takes away.
run:
  ld a, [hl+]
  or a
  ret z
  ld [FOP], a
  ld de, FTO
  ld b, 3
.slot:
  push bc
  ld a, [hl+]
  push hl
  ld l, a
  ld h, 0
  add hl, hl
  add hl, hl
  add hl, hl
  add hl, hl
  add hl, hl
  ld a, l
  ld [de], a
  inc de
  ld a, h
  add a, $d0
  ld [de], a
  inc de
  pop hl
  pop bc
  dec b
  jr nz, .slot
  push hl
  ld a, [FOP]
  dec a
  jr z, .mul
  dec a
  jr z, .add
  call fsub
  jr .ran
.add:
  call fadd
  jr .ran
.mul:
  call fmul
.ran:
  pop hl
  jr run
FOP = $CCF4
FTO = $CCF5
FA = $CCF7
FB = $CCF9

; de = FB, hl = FA, and the sum goes to W
fadd:
  call operands
  ld c, lo(W)
  or a
  ld b, 32
.byte:
  ld a, [de]
  adc a, [hl]
  ldh [c], a
  inc hl
  inc de
  inc c
  dec b
  jr nz, .byte
  ; 2^256 is 38 here
  ld d, 2
.fold:
  sbc a, a
  and 38
  ld hl, W
  add a, [hl]
  ld [hl+], a
  ld b, 31
.carry:
  ld a, [hl]
  adc a, 0
  ld [hl+], a
  dec b
  jr nz, .carry
  dec d
  jr nz, .fold
store:
  ld a, [FTO]
  ld e, a
  ld a, [FTO + 1]
  ld d, a
  ld hl, W
  ld b, 32
  jp copy

fsub:
  call operands
  ld c, lo(W)
  or a
  ld b, 32
.byte:
  push bc
  ld a, [de]
  ld b, a
  ld a, [hl+]
  sbc a, b
  pop bc
  ldh [c], a
  inc de
  inc c
  dec b
  jr nz, .byte
  ld d, 2
.fold:
  sbc a, a
  and 38
  ld c, a
  ld hl, W
  ld a, [hl]
  sub c
  ld [hl+], a
  ld b, 31
.carry:
  ld a, [hl]
  sbc a, 0
  ld [hl+], a
  dec b
  jr nz, .carry
  dec d
  jr nz, .fold
  jr store

operands:
  ld a, [FB]
  ld e, a
  ld a, [FB + 1]
  ld d, a
  ld a, [FA]
  ld l, a
  ld a, [FA + 1]
  ld h, a
  ret

fmul:
  call operands
  push hl
  ld h, d
  ld l, e
  ld c, lo(M)
  ld b, 32
.in:
  ld a, [hl+]
  ldh [c], a
  inc c
  dec b
  jr nz, .in
  ld c, lo(W)
  ld b, 32
  xor a
.zero:
  ldh [c], a
  inc c
  dec b
  jr nz, .zero
  pop hl
  ld de, LOWS
  ld a, 32
.row:
  push af
  ld a, [hl+]
  push hl
  push de
  ld b, a
  call mulrow               ; W = (W + b * M) / 256, and a = the byte that falls out
  pop de
  ld [de], a
  inc de
  pop hl
  pop af
  dec a
  jr nz, .row
  ; W = LOWS + 38 * W
  ld de, LOWS
  ld c, lo(W)
  ld b, 0                   ; what is carried
.fold:
  ldh a, [c]
  ld l, a
  ld h, hi(TIMES38)
  ld a, [de]
  add a, b
  ld b, 0
  rl b
  add a, [hl]
  ldh [c], a
  inc h
  ld a, [hl]
  adc a, b
  ld b, a
  inc e
  inc c
  ld a, c
  cp lo(W) + 32
  jr nz, .fold
  ; what is carried is below 39, and counts 38 times again
  ld d, 2
.again:
  ld l, b
  ld h, hi(TIMES38)
  ld c, [hl]
  inc h
  ld b, [hl]
  ld hl, W
  ld a, [hl]
  add a, c
  ld [hl+], a
  ld a, [hl]
  adc a, b
  ld [hl+], a
  ld c, 30
.carry:
  ld a, [hl]
  adc a, 0
  ld [hl+], a
  dec c
  jr nz, .carry
  ld a, 0
  adc a, 0
  ld b, a
  dec d
  jr nz, .again
  jp store

; the base point -------------------------------------------------------------

; slots: X Y Z T are 0 to 3, the table's three are 4 to 6, and 7 is the third one's negative
; Turns the scalar at RSCAL into 64 digits from -8 to 8.
digits:
  ld hl, RSCAL
  ld de, DIG
  ld b, 32
.split:
  ld a, [hl]
  and 15
  ld [de], a
  inc de
  ld a, [hl+]
  swap a
  and 15
  ld [de], a
  inc de
  dec b
  jr nz, .split
  ld hl, DIG
  ld b, 63
  ld c, 0
.carry:
  ld a, [hl]
  add a, c
  ld c, a
  add a, 8
  swap a
  and 15
  ld d, a                   ; 1 if this digit is above 7
  swap a
  ld e, a
  ld a, c
  sub e
  ld [hl+], a
  ld c, d
  dec b
  jr nz, .carry
  ld a, [hl]
  add a, c
  ld [hl], a
  ret

; Adds digit STEP times its power of 16 to the point.
addstep:
  ld a, [STEP]
  ld l, a
  ld h, hi(DIG)
  ld c, [hl]                ; the digit
  ld a, c
  add a, a
  sbc a, a
  ld b, a                   ; $ff if it is below 0
  xor c
  sub b
  ld c, a                   ; its size, 0 to 8
  ld a, b
  ld [BITS], a
  ; the row is STEP / 2. Sixteen rows of nine points fit in a bank
  ld a, [STEP]
  srl a
  ld e, a
  swap a
  and 15
  add a, 2
  ld [$2000], a
  ld a, e
  and 15
  ld e, a
  add a, a
  add a, a
  add a, a
  add a, e                  ; row * 9
  add a, c
  ld l, a
  ld h, 0
  ld d, h
  ld e, l
  add hl, hl
  add hl, de                ; * 3
  add hl, hl
  add hl, hl
  add hl, hl
  add hl, hl
  add hl, hl                ; * 32
  ld de, $4000
  add hl, de
  ld de, $D080
  ld b, 96
  call copy
  ld a, 1
  ld [$2000], a
  ld hl, NEGATE
  call run
  ld a, [BITS]
  and lo(MINUS - PLUS)
  ld e, a
  ld a, [BITS]
  and hi(MINUS - PLUS)
  ld d, a
  ld hl, PLUS
  add hl, de
  jp run

NEGATE: db 3, 7, 30, 6, 0   ; slot 30 is 0
PLUS: db 3, 8, 1, 0, 2, 9, 1, 0, 1, 10, 8, 5, 1, 11, 9, 4, 1, 12, 3, 6
db 2, 13, 2, 2, 3, 14, 11, 10, 3, 15, 13, 12, 2, 16, 13, 12, 2, 17, 11, 10
db 1, 0, 14, 15, 1, 1, 16, 17, 1, 2, 15, 16, 1, 3, 14, 17, 0
MINUS: db 3, 8, 1, 0, 2, 9, 1, 0, 1, 10, 8, 4, 1, 11, 9, 5, 1, 12, 3, 7
db 2, 13, 2, 2, 3, 14, 11, 10, 3, 15, 13, 12, 2, 16, 13, 12, 2, 17, 11, 10
db 1, 0, 14, 15, 1, 1, 16, 17, 1, 2, 15, 16, 1, 3, 14, 17, 0
TWICE: db 1, 10, 0, 0, 1, 11, 1, 1, 1, 12, 2, 2, 2, 12, 12, 12, 2, 8, 0, 1, 1, 8, 8, 8
db 2, 17, 10, 11, 3, 14, 17, 8, 3, 16, 10, 11, 2, 15, 12, 16
db 1, 0, 14, 15, 1, 1, 16, 17, 1, 2, 15, 16, 1, 3, 14, 17, 0

; SIG's first half = RSCAL times the base point
basemul:
  call digits
  ld a, 2
  ldh [$70], a
  ; the point 0 is X 0, Y 1, Z 1, T 0
  ld hl, $D000
  ld bc, 1024
  ld d, 0
  call fill
  ld a, 1
  ld [$D020], a
  ld [$D040], a
  ld [STEP], a
.odd:
  call addstep
  call progress
  ld hl, STEP
  inc [hl]
  inc [hl]
  bit 6, [hl]
  jr z, .odd
  ld b, 4
.twice:
  push bc
  ld hl, TWICE
  call run
  pop bc
  dec b
  jr nz, .twice
  xor a
  ld [STEP], a
.even:
  call addstep
  call progress
  ld hl, STEP
  inc [hl]
  inc [hl]
  bit 6, [hl]
  jr z, .even
  ; 1 / Z = Z^(p - 2)
  ld hl, COPYZ
  call run
  ld hl, INVERT
.power:
  ld a, [hl+]
  or a
  jr z, .inverted
  ld b, a                   ; square slot 20 this many times
.square:
  push bc
  push hl
  ld hl, SQUARE
  call run
  pop hl
  pop bc
  dec b
  jr nz, .square
  call run
  push hl
  call progress
  pop hl
  jr .power
.inverted:
  ld hl, AFFINE
  call run
  ; Y in its smallest form, with X's lowest bit on top
  ld hl, $D000 + 22 * 32
  call least
  ld hl, $D000 + 23 * 32
  call least
  ld a, [$D000 + 22 * 32]
  rrca
  and $80
  ld hl, $D000 + 23 * 32 + 31
  or [hl]
  ld [hl], a
  ld hl, $D000 + 23 * 32
  ld de, SIG
  ld b, 32
  call copy
  ; how the point got here must not stay either
  ld hl, $D000
  ld bc, 1024
  ld d, 0
  call fill
  ld hl, W
  ld bc, 64
  ld d, 0
  call fill
  ld hl, LOWS
  ld bc, 32
  ld d, 0
  call fill
  ld a, 1
  ldh [$70], a
  ret

COPYZ: db 2, 20, 2, 30, 0
SQUARE: db 1, 20, 20, 20, 0
AFFINE: db 1, 22, 0, 20, 1, 23, 1, 20, 0

; The number at hl modulo 2^255 - 19, exactly
least:
  push hl
  ld b, 2
.top:
  push bc
  ld a, l
  add a, 31
  ld l, a
  ld a, [hl]
  ld b, a
  and $7f
  ld [hl], a
  ld a, l
  sub 31
  ld l, a
  ld a, b
  rlca
  and 1
  ld b, a
  add a, a
  add a, a
  add a, a
  add a, b
  add a, b
  add a, b                  ; 11
  ld c, a
  ld a, b
  add a, a
  add a, a
  add a, a
  add a, c                  ; 19
  call plus
  pop bc
  dec b
  jr nz, .top
  ; now below 2^255. If adding 19 reaches 2^255, that is the answer without the top bit. If not, take 19 off again
  ld a, 19
  call plus
  ld a, l
  add a, 31
  ld l, a
  ld a, [hl]
  add a, a
  sbc a, a
  cpl
  and 19
  ld c, a
  ld a, [hl]
  and $7f
  ld [hl], a
  pop hl
  ld a, [hl]
  sub c
  ld [hl+], a
  ld b, 31
.borrow:
  ld a, [hl]
  sbc a, 0
  ld [hl+], a
  dec b
  jr nz, .borrow
  ret
; [hl] += a. Keeps hl.
plus:
  push hl
  add a, [hl]
  ld [hl+], a
  ld b, 31
.carry:
  ld a, [hl]
  adc a, 0
  ld [hl+], a
  dec b
  jr nz, .carry
  pop hl
  ret

; the signature --------------------------------------------------------------

; SECRET = the clamped scalar and the prefix that come from SEED
expand:
  call shastart
  ld hl, SEED
  ld bc, 32
  call shaadd
  ld de, SECRET
  call shaend
  ld hl, SECRET
  ld a, [hl]
  and $f8
  ld [hl], a
  ld hl, SECRET + 31
  ld a, [hl]
  and $3f
  or $40
  ld [hl], a
  ret

; Signs the MLEN bytes at MSG with SEED. PUBKEY must be its public key.
sign:
  call expand
  ; r = the hash of the prefix and the message
  call shastart
  ld hl, SECRET + 32
  ld bc, 32
  call shaadd
  call themessage
  ld de, WIDE
  call shaend
  ld de, RSCAL
  call reduce
  call basemul
  ; k = the hash of R, the public key and the message
  call shastart
  ld hl, SIG
  ld bc, 32
  call shaadd
  ld hl, PUBKEY
  ld bc, 32
  call shaadd
  call themessage
  ld de, WIDE
  call shaend
  ld de, KSCAL
  call reduce
  ; the secret modulo L, so that the sums below stay small
  ld hl, WIDE
  ld bc, 64
  ld d, 0
  call fill
  ld hl, SECRET
  ld de, WIDE
  ld b, 32
  call copy
  ld de, SECRET
  call reduce
  call combine
  ; leave nothing secret behind
  ld hl, SECRET
  ld bc, SIG - SECRET
  ld d, 0
  call fill
  ld hl, SHAH
  ld bc, 288
  ld d, 0
  call fill
  ld hl, DIG
  ld bc, 64
  ld d, 0
  jp fill

themessage:
  ld a, [MLEN]
  ld c, a
  ld a, [MLEN + 1]
  ld b, a
  ld hl, MSG
  jp shaadd

; the screens for it ----------------------------------------------------------
TICKS = $CCF3

; One more part done: 75 of them in all, four to a block.
progress:
  ld hl, TICKS
  inc [hl]
  ld a, [hl]
  and 3
  ret nz
  ld a, [hl]
  rrca
  rrca
  and 31
  add a, $40                ; row 10
  ld l, a
  ld a, [MAP]
  add a, $99
  ld h, a
  xor a
  ldh [$4F], a
.busy:
  ldh a, [$41]
  and 2
  jr nz, .busy
  ld [hl], 95
  ret

signscreen:
  call plain
  ld hl, TSIGNING
  call puts
  ld hl, TBARS
  ld de, TNOTHING
  call frame
  xor a
  ld [TICKS], a
  ret
signed:
  call plain
  ld hl, TSIGNED
  call puts
  call sig58
  ld hl, TWITH
  call puts
  ld hl, PUBKEY
  call address
  ld hl, TBARS
  ld de, TBACK
  call frame
  jp give                   ; over the link cable too, until a button is pressed

; Prints SIG in base58, as explorers do.
sig58:
  ld hl, SIG
  ld de, BUF
  ld b, 64
  call copy
  ld hl, SIG
.ones:
  ld a, [hl+]
  or a
  jr nz, .rest
  ld a, '1'
  call putc
  jr .ones
.rest:
  ld de, DIGITS + 90
  xor a
  ld [de], a
.digit:
  push de
  ld hl, BUF
  ld c, 64
  ld e, 58
  call divide
  ld hl, LETTERS
  add a, l
  ld l, a
  jr nc, .same
  inc h
.same:
  ld a, [hl]
  pop de
  dec de
  ld [de], a
  ld hl, BUF
  ld b, 64
  xor a
.zero:
  or [hl]
  inc hl
  dec b
  jr nz, .zero
  or a
  jr nz, .digit
  ld h, d
  ld l, e
  jp puts

TSIGNING: db 3, "Signing", 10, 1, "on an 8-bit CPU that", "can't multiply.", 0
TNOTHING: db 0
TSIGNED: db 3, "SIGNED", 10, 1, 0
TWITH: db 10, 6, "With", 10, 0
