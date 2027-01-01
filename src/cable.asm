; The link cable. The other side gives the clock, and waits at least a millisecond between bytes.
;
; In:  "RAT1", the length in two bytes, the message, and the CRC-16 of the length and the message, low byte first each time.
;      With each byte, the Game Boy sends back the one before it, so the other side sees at once if something goes wrong.
; Out: "RSIG", the 64 bytes of the signature, and their CRC-16, over and over, for as long as the signature is on the screen.
;
; What comes in is read, shown and refused just like any other transaction. Nothing can be changed or signed from the cable.
MOST = 1167                 ; a message with one signature that fits in a packet

cable:
  ld hl, TCABLE
.say:
  push hl
  call plain
  pop hl
  call puts
  ld hl, TBARC
  ld de, TSTOP
  call frame
  xor a
  ldh [$01], a
  ld a, $80
  ldh [$02], a
.hunt:
  ld hl, TMAGIC
  ld d, 4
.magic:
  call take
  jr c, .none
  cp [hl]
  jr nz, .other
  inc hl
  dec d
  jr nz, .magic
  ld bc, $FFFF
  call take
  jr c, .lost
  ld [MLEN], a
  ld e, a
  call crc
  call take
  jr c, .lost
  ld [MLEN + 1], a
  ld d, a
  call crc
  or e
  jr z, .broken
  ld a, e
  sub (MOST + 1) & 255
  ld a, d
  sbc a, (MOST + 1) >> 8
  jr nc, .broken
  ld hl, MSG
.byte:
  call take
  jr c, .lost
  ld [hl+], a
  call crc
  dec de
  ld a, d
  or e
  jr nz, .byte
  call take
  jr c, .lost
  cp c
  jr nz, .broken
  call take
  jr c, .lost
  cp b
  jr nz, .broken
  jp read
.other:
  cp 'R'                    ; it may be the start of the next one
  jr nz, .hunt
  ld hl, TMAGIC + 1
  ld d, 3
  jr .magic
.none:
  or a
  jr nz, .hunt
  jp menu
.lost:
  or a
  jp z, menu
.broken:
  ld hl, TBROKEN
  jp .say

; a = the next byte from the cable. Carry if there is none: then a is 0 if B was pressed, and 1 if nothing came for a while.
; Keeps bc, de and hl.
take:
  push bc
  push de
  ld de, 0
.poll:
  ldh a, [$02]
  rla
  jr nc, .got
  call now
  and $20
  jr nz, .stop
  dec de
  ld a, d
  or e
  jr nz, .poll
  inc a
  jr .out
.stop:
  xor a
.out:
  scf
  jr .end
.got:
  ld a, $80                 ; the byte stays where it is, so it goes back with the next one
  ld d, a
  ldh a, [$01]
  ld e, a
  ld a, d
  ldh [$02], a
  ld a, e
  or a
.end:
  pop de
  pop bc
  ret

; Takes a into the CRC-16 in bc: the polynomial $1021, from $FFFF. Keeps a, de and hl.
crc:
  push af
  push de
  xor b
  ld b, a
  ld d, 8
.bit:
  sla c
  rl b
  jr nc, .same
  ld a, b
  xor $10
  ld b, a
  ld a, c
  xor $21
  ld c, a
.same:
  dec d
  jr nz, .bit
  pop de
  pop af
  ret

; Gives the signature to the cable until a button is pressed.
give:
  ld hl, TGIVE
  ld de, BUF
  ld b, 4
  call copy
  ld hl, SIG
  ld b, 64
  call copy
  ld hl, SIG
  ld bc, $FFFF
  ld d, 64
.sum:
  ld a, [hl+]
  call crc
  dec d
  jr nz, .sum
  ld hl, BUF + 68
  ld [hl], c
  inc hl
  ld [hl], b
.again:
  ld hl, BUF
  ld e, 70
.next:
  ld a, [hl+]
  ldh [$01], a
  ld a, $80
  ldh [$02], a
.hold:
  call now
  and $F0
  jp nz, menu
  ldh a, [$02]
  rla
  jr c, .hold
  dec e
  jr nz, .next
  jr .again

TMAGIC: db "RAT1"
TGIVE: db "RSIG"
TBARC: db "Link cable", 0
TSTOP: db "B: stop", 0
TCABLE: db 10, 3, "Waiting for the", 10, "other side.", 10, 0
TBROKEN: db 10, 4, "It didn't arrive", 10, "whole.", 10, 1, "Send it again.", 10, 0
