; ---- reading a Solana message ----
; Everything is checked before anything is shown: lengths, counts, account numbers, and that nothing follows the end.
; It takes legacy and version 0 messages, and refuses what the runtime's own `sanitize` refuses.

; in: MSG, MLEN. out: carry and a = why, or no carry and the fields below filled in.
parse:
  ld [FAILSP], sp
  ; a transaction with one signature has room for 1167 bytes, and one with none doesn't exist
  ld a, [MLEN]
  sub lo(1168)
  ld a, [MLEN + 1]
  sbc a, hi(1168)
  ld b, 7
  jp nc, fail
  ld hl, MSG
  ld a, [MLEN]
  add a, l
  ldh [END], a
  ld a, [MLEN + 1]
  adc a, h
  ldh [END + 1], a
  xor a
  ld [VERSION], a
  ld [NLOOK], a
  ld [LOADW], a
  ld [LOADR], a
  call getb
  bit 7, a
  jr z, .legacy
  cp $80
  ld b, 3
  jp nz, fail
  ld a, 1
  ld [VERSION], a
  call getb
  bit 7, a
  ld b, 4
  jp nz, fail
.legacy:
  ld [NSIGN], a
  call getb
  ld [ROSIGN], a
  call getb
  ld [ROREST], a
  call compact
  ld a, b
  or a
  ld b, 7
  jp nz, fail
  ld a, c
  ld [NKEYS], a
  ld a, l
  ld [KEYS], a
  ld a, h
  ld [KEYS + 1], a
  ; The first signer pays, so it can't be read-only. Signers and the read-only rest must fit.
  ld a, [NSIGN]
  ld c, a
  ld a, [ROSIGN]
  cp c
  ld b, 4
  jp nc, fail
  ld a, [ROREST]
  add a, c
  jp c, fail
  ld c, a
  ld a, [NKEYS]
  cp c
  jp c, fail
  call times32
  call skip
  ld a, l
  ld [HASHP], a
  ld a, h
  ld [HASHP + 1], a
  ld bc, 32
  call skip
  ; the instructions
  call compact
  ld a, b
  or a
  jr nz, .many
  ld a, c
  cp 65
  jr nc, .many
  ld [NIX], a
  ld de, IXT
  or a
  jr z, .ixdone
.ix:
  push af
  ld a, l
  ld [de], a
  inc de
  ld a, h
  ld [de], a
  inc de
  push de
  call getb
  call compact
  call skip
  call compact
  call skip
  pop de
  pop af
  dec a
  jr nz, .ix
.ixdone:
  ld a, [VERSION]
  or a
  jr z, .ended
  ; version 0: accounts whose addresses are in a table on chain
  call compact
  ld a, b
  or a
  jr nz, .many
  ld a, c
  ld [NLOOK], a
  ld a, l
  ld [LOOKP], a
  ld a, h
  ld [LOOKP + 1], a
  ld a, c
  or a
  jr z, .ended
.look:
  push af
  ld bc, 32
  call skip
  call compact
  ld a, [LOADW]
  ld d, c
  call count
  ld [LOADW], a
  call skip
  call compact
  ld a, c
  or d
  ld a, 9
  jr z, .failpop
  ld a, [LOADR]
  call count
  ld [LOADR], a
  call skip
  pop af
  dec a
  jr nz, .look
  jr .ended
.failpop:
  ld b, a
  jp fail
.many:
  ld b, 7
  jp fail
.ended:
  ldh a, [END]
  cp l
  jr nz, .extra
  ldh a, [END + 1]
  cp h
  jr nz, .extra
  ; how many accounts there are in all, 256 at most
  ld a, [NKEYS]
  ld l, a
  ld h, 0
  ld b, h
  ld a, [LOADW]
  ld c, a
  add hl, bc
  ld a, [LOADR]
  ld c, a
  add hl, bc
  ld a, l
  ld [TOTAL], a
  ld a, h
  ld [TOTAL + 1], a
  or a
  jr z, .fits
  dec a
  or l
  jr nz, .many
.fits:
  ; every number that an instruction uses must be one of those
  ld a, [NIX]
  or a
  ret z
  ld de, IXT
.check:
  push af
  ld a, [de]
  ld l, a
  inc de
  ld a, [de]
  ld h, a
  inc de
  push de
  call getb
  ld b, 6
  or a
  jp z, fail
  ld c, a
  ld a, [NKEYS]
  dec a
  cp c
  jp c, fail
  call compact
  ld a, [TOTAL + 1]
  or a
  jr nz, .next
  ld a, [TOTAL]
  ld d, a
.acc:
  ld a, b
  or c
  jr z, .next
  ld a, [hl+]
  cp d
  dec bc
  jr c, .acc
  ld b, 5
  jp fail
.next:
  pop de
  pop af
  dec a
  jr nz, .check
  ret                       ; or a / dec a left no carry
.extra:
  ld b, 8
  jp fail

; a + bc, which must stay below 256
count:
  add a, c
  jr c, .no
  ld e, a
  ld a, b
  or a
  jr nz, .no
  ld a, e
  ret
.no:
  ld b, 7
  jp fail

; Leaves `parse` from any depth. b says why.
fail:
  ld a, [FAILSP]
  ld l, a
  ld a, [FAILSP + 1]
  ld h, a
  ld sp, hl
  ld a, b
  scf
  ret

; a = the next byte. Keeps the rest.
getb:
  ldh a, [END]
  cp l
  jr nz, .ok
  ldh a, [END + 1]
  cp h
  jr nz, .ok
  ld b, 1
  jr fail
.ok:
  ld a, [hl+]
  ret

; hl += bc, if that many bytes are left
skip:
  add hl, bc
  jr c, .short              ; past the end of memory, and round to its start
  ldh a, [END]
  sub l
  ldh a, [END + 1]
  sbc a, h
  ret nc
.short:
  ld b, 1
  jr fail

; bc = a length in Solana's one to three byte form. Only the shortest form is allowed.
compact:
  call getb
  ld c, a
  ld b, 0
  bit 7, a
  ret z
  call getb
  or a
  jr z, .bad
  push af
  and $7f
  srl a
  ld b, a
  jr c, .odd
  res 7, c
.odd:
  pop af
  bit 7, a
  ret z
  push bc
  call getb
  pop bc
  or a
  jr z, .bad
  cp 4
  jr nc, .bad
  rrca
  rrca
  or b
  ld b, a
  ret
.bad:
  ld b, 2
  jr fail

; bc = NKEYS * 32
times32:
  ld a, [NKEYS]
  swap a
  ld c, a
  and $0f
  ld b, a
  ld a, c
  and $f0
  ld c, a
  sla c
  rl b
  ret
