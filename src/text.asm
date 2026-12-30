; ---- text ----
; A page can be longer than the screen. It is printed whole every time, and only the rows that show are kept.

; Starts a page: its first row is row 0, and TOP is the row at the top of the screen.
begin:
  xor a
  ldh [ROW], a
  ldh [ROW + 1], a
  ldh [COL], a
  ld hl, SHADOW
  ld bc, 360
  ld d, ' ' - 32
  call fill
  ld hl, ATTR
  ld bc, 360
  ld d, 0
  call fill
setrow:
  ld a, [TOP]
  ld l, a
  ld a, [TOP + 1]
  ld h, a
  ldh a, [ROW]
  sub l
  ld l, a
  ldh a, [ROW + 1]
  sbc a, h
  jr nz, .hidden
  ld a, l
  cp 16
  jr nc, .hidden
  inc a
  call rowat
  ld a, l
  ldh [CUR], a
  ld a, h
  ldh [CUR + 1], a
  ld a, 1
  ldh [VIS], a
  ret
.hidden:
  xor a
  ldh [VIS], a
  ret

; hl = where row a is in SHADOW
rowat:
  ld l, a
  ld h, 0
  add hl, hl
  add hl, hl
  ld d, h
  ld e, l
  add hl, hl
  add hl, hl
  add hl, de
  ld de, SHADOW
  add hl, de
  ret

fill:
  ld a, d
  ld [hl+], a
  dec bc
  ld a, b
  or c
  jr nz, fill
  ret

; Prints character a. Keeps every other register.
putc:
  push hl
  push de
  push bc
  sub 32
  cp 95
  jr c, .known
  ld a, 95                  ; what has no picture shows as a block, so nothing is invisible
.known:
  ld b, a
  ldh a, [VIS]
  or a
  jr z, .on
  ldh a, [CUR]
  ld l, a
  ldh a, [CUR + 1]
  ld h, a
  ld [hl], b
  inc hl
  ld a, l
  ldh [CUR], a
  ld a, h
  ldh [CUR + 1], a
  dec hl
  inc h
  inc h
  ldh a, [INK]
  ld [hl], a
.on:
  ldh a, [COL]
  inc a
  ldh [COL], a
  cp 20
  call z, newrow
  pop bc
  pop de
  pop hl
  ret

newrow:
  xor a
  ldh [COL], a
  ld hl, ROW
  inc [hl]
  jr nz, setrow
  inc hl
  inc [hl]
  jr setrow

; Ends the row, unless it is still empty.
nl:
  ldh a, [COL]
  or a
  ret z
gap:
  push hl
  push de
  push bc
  call newrow
  pop bc
  pop de
  pop hl
  ret

; Prints the text at hl, which ends with a 0. $01 to $08 in it set the ink to 0 to 7, and $0a ends a row.
puts:
  ld a, [hl+]
  or a
  ret z
  cp 10
  jr z, .row
  cp 9
  jr c, .ink
  call putc
  jr puts
.row:
  call nl
  jr puts
.ink:
  dec a
  ldh [INK], a
  jr puts

; Divides the c bytes at hl, highest first, by e (up to 127). a = what is left over.
divide:
  xor a
.byte:
  ld d, [hl]
  ld b, 8
.bit:
  sla d
  rla
  cp e
  jr c, .less
  sub e
  inc d
.less:
  dec b
  jr nz, .bit
  ld [hl], d
  inc hl
  dec c
  jr nz, .byte
  ret

; Writes the 32 bytes at hl as base58 to de, with a 0 after it. de moves on to after that.
base58:
  push de
  ld de, BUF
  ld b, 32
  call copy
  ld de, DIGITS + 45
.digit:
  push de
  ld hl, BUF
  ld bc, 32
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
  ld b, 32
  xor a
.zero:
  or [hl]
  inc hl
  dec b
  jr nz, .zero
  or a
  jr nz, .digit
  ; Each byte that is 0 at the start is a `1`. The number itself starts with its first digit that isn't.
  ld h, d
  ld l, e
  ld a, [hl]
  cp '1'
  jr nz, .some
  inc hl                    ; the number is 0
.some:
  pop de
  push hl
  ld hl, KEYSRC
  ld a, [hl+]
  ld h, [hl]
  ld l, a
  ld b, 32
.ones:
  ld a, [hl+]
  or a
  jr nz, .rest
  ld a, '1'
  ld [de], a
  inc de
  dec b
  jr nz, .ones
.rest:
  pop hl
.out:
  ld a, l
  cp lo(DIGITS + 45)
  jr z, .end
  ld a, [hl+]
  ld [de], a
  inc de
  jr .out
.end:
  xor a
  ld [de], a
  inc de
  ret

; base58 of the key at hl
key58:
  ld a, l
  ld [KEYSRC], a
  ld a, h
  ld [KEYSRC + 1], a
  jr base58

copy:
  ld a, [hl+]
  ld [de], a
  inc de
  dec b
  jr nz, copy
  ret

; Prints the c-byte number at hl, lowest byte first, with the last b digits after a point.
number:
  ld a, b
  ld [PLACES], a
  ld a, c
  ld [NLEN], a
  ld de, BUF
  ld b, 0
  add hl, bc
.turn:
  dec hl
  ld a, [hl]
  ld [de], a
  inc de
  dec c
  jr nz, .turn
  ld de, DIGITS + 45
  ld a, [PLACES]
  inc a
  ld [LEAST], a             ; at least one digit before the point
.digit:
  push de
  ld hl, BUF
  ld a, [NLEN]
  ld c, a
  ld e, 10
  call divide
  pop de
  dec de
  add a, '0'
  ld [de], a
  ld hl, LEAST
  ld a, [hl]
  or a
  jr z, .done
  dec [hl]
.done:
  ld hl, BUF
  ld a, [NLEN]
  ld b, a
  xor a
.zero:
  or [hl]
  inc hl
  dec b
  jr nz, .zero
  ld hl, LEAST
  or [hl]
  jr nz, .digit
  ; zeros at the end of a fraction say nothing
  ld hl, DIGITS + 45
  ld a, [PLACES]
  ld b, a
.trim:
  ld a, b
  or a
  jr z, .print
  dec hl
  ld a, [hl]
  inc hl
  cp '0'
  jr nz, .print
  dec hl
  dec b
  jr .trim
.print:
  ; hl = the end, b = digits after the point, de = the start
  ld a, l
  sub e
  sub b
  ld c, a
  ld h, d
  ld l, e
.whole:
  ld a, [hl+]
  call putc
  dec c
  jr nz, .whole
  ld a, b
  or a
  ret z
  ld a, '.'
  call putc
.part:
  ld a, [hl+]
  call putc
  dec b
  jr nz, .part
  ret

; Prints a as a number up to 255.
small:
  ld [ONE], a
  push hl
  push bc
  push de
  ld hl, ONE
  ld bc, $0001
  call number
  pop de
  pop bc
  pop hl
  ret

hex:
  push af
  swap a
  call .half
  pop af
.half:
  and 15
  add a, '0'
  cp '9' + 1
  jp c, putc
  add a, 'a' - '9' - 1
  jp putc
