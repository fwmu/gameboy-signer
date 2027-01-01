; Pocket Signer: reads a whole Solana transaction on a Game Boy Color, shows all of it, and signs it.
; Build with tools/build.py. No library, no other program: this is all that runs.

; memory
VARS = $C000
MLEN = $C000
END = $FF80
ROW = $FF82
COL = $FF84
CUR = $FF85
VIS = $FF87
INK = $FF88
PRESSED = $FF89
HELD = $FF8A
FAILSP = $C002
VERSION = $C004
NSIGN = $C005
ROSIGN = $C006
ROREST = $C007
NKEYS = $C008
KEYS = $C009
HASHP = $C00B
NIX = $C00D
NLOOK = $C00E
LOOKP = $C00F
LOADW = $C011
LOADR = $C012
TOTAL = $C013
TOP = $C015
KEYSRC = $C017
PLACES = $C019
NLEN = $C01A
LEAST = $C01B
ONE = $C01C
PROG = $C01D
ACCP = $C01E
ACCN = $C020
DATP = $C022
DATN = $C024
KNOWNOW = $C026
IXNOW = $C027
WASINK = $C028
READY = $C029
PAGE = $C02B
WHY = $C02C
MAP = $C02D
CHOICE = $C02E
MORE = $C02F
ASKED = $C030
BUF = $C040
DIGITS = $C080
ONE58 = $C0B0
IXT = $C100
SEEN = $C180
SHADOW = $C200
ATTR = $C400
KEY58 = $C600
MSG = $D000

org $40
reti
org $100
nop
jp main
org $104
db $CE,$ED,$66,$66,$CC,$0D,$00,$0B,$03,$73,$00,$83,$00,$0C,$00,$0D,$00,$08,$11,$1F,$88,$89,$00,$0E
db $DC,$CC,$6E,$E6,$DD,$DD,$D9,$99,$BB,$BB,$67,$63,$6E,$0E,$EC,$CC,$DD,$DC,$99,$9F,$BB,$B9,$33,$3E
db "POCKETSIGNR"
org $143
db $C0                      ; Game Boy Color only
org $147
db 1, 1                     ; MBC1, 64 KB
org $150

main:
  di
  ld sp, $D000
  ldh a, [$4D]
  bit 7, a
  jr nz, .fast
  ld a, 1
  ldh [$4D], a
  ld a, $30
  ldh [$00], a
  stop
.fast:
  xor a
  ldh [$42], a
  ldh [$43], a
  ldh [HELD], a
  ldh [INK], a
  inc a
  ldh [$FF], a              ; only the vblank wakes `halt`
  ld hl, VARS
  ld bc, $FF0
  ld d, 0
  call fill
  call screen
  ld a, [FIRST]
  ld [CHOICE], a
  jp menu

; Loads the letters and the colours, and empties both maps.
screen:
  ldh a, [$40]
  rla
  jr nc, .off
.dark:
  ldh a, [$44]
  cp 144
  jr nz, .dark
  xor a
  ldh [$40], a
.off:
  xor a
  ldh [$4F], a
  ld hl, $8000
  ld de, FONT
  ld bc, 1536
.tile:
  ld a, [de]
  inc de
  ld [hl+], a
  dec bc
  ld a, b
  or c
  jr nz, .tile
  ld a, $80
  ldh [$68], a
  ld hl, COLORS
  ld b, 64
.color:
  ld a, [hl+]
  ldh [$69], a
  dec b
  jr nz, .color
  ld hl, $9800
  ld bc, $800
  ld d, 0
  call fill
  ld a, 1
  ldh [$4F], a
  ld hl, $9800
  ld bc, $800
  ld d, 0
  call fill
  ld a, $91
  ldh [$40], a
  ret

; ---- pick a transaction ----
menu:
  call plain
  ld hl, TMENU
  call puts
  ld b, 0
.line:
  ld a, [CHOICE]
  cp b
  ld a, 0
  jr nz, .not
  ld a, 2
.not:
  ldh [INK], a
  ld a, b
  add a, a
  add a, a
  ld hl, DEMOS
  add a, l
  ld l, a
  jr nc, .same
  inc h
.same:
  ld a, [hl+]
  ld h, [hl]
  ld l, a
  call puts
  call nl
  call gap
  inc b
  ld a, b
  cp NDEMOS
  jr nz, .line
  ld hl, TBAR
  ld de, TPICK
  call frame
.keys:
  call press
  bit 2, a
  jr nz, .up
  bit 3, a
  jr nz, .down
  and $90
  jr z, .keys
  ld a, [CHOICE]
  add a, a
  add a, a
  ld hl, DEMOS + 2
  add a, l
  ld l, a
  jr nc, .same2
  inc h
.same2:
  ld a, [hl+]
  ld h, [hl]
  ld l, a
  ld a, h
  or a
  jp z, cable               ; the last line has no transaction of its own
  ; length, then the message
  ld a, [hl+]
  ld c, a
  ld [MLEN], a
  ld a, [hl+]
  ld b, a
  ld [MLEN + 1], a
  ld de, MSG
.byte:
  ld a, [hl+]
  ld [de], a
  inc de
  dec bc
  ld a, b
  or c
  jr nz, .byte
  jr read
.up:
  ld a, [CHOICE]
  or a
  jr z, .keys
  dec a
  jr .move
.down:
  ld a, [CHOICE]
  inc a
  cp NDEMOS
  jr z, .keys
.move:
  ld [CHOICE], a
  jp menu

; ---- read it ----
read:
  call parse
  jr nc, .good
  ld [WHY], a
  call plain
  ld hl, TREFUSED
  call puts
  ld a, [WHY]
  dec a
  add a, a
  ld hl, WHYS
  add a, l
  ld l, a
  jr nc, .same
  inc h
.same:
  ld a, [hl+]
  ld h, [hl]
  ld l, a
  call puts
  ld hl, TBAR
  ld de, TBACK
  call frame
.wait:
  call press
  and $F0
  jr z, .wait
  jp menu
.good:
  call names
  call plainsend
  jp z, quick
review:
  ld hl, SEEN
  ld bc, 66
  ld d, 0
  call fill
  xor a
  ld [PAGE], a

newpage:
  xor a
  ld [TOP], a
  ld [TOP + 1], a
; Draws PAGE from row TOP on, and notes if its end shows.
draw:
  xor a
  ldh [INK], a
  ld [READY + 1], a
  call begin
  ld a, [PAGE]
  or a
  jr nz, .step
  call overview
  jr .drawn
.step:
  ld b, a
  ld a, [NIX]
  cp b
  jp c, signpage
  ld a, b
  dec a
  ld [IXNOW], a
  call instruction
.drawn:
  call nl
  ; rows after the last one that shows: ROW - TOP - 16
  ld a, [TOP]
  ld l, a
  ld a, [TOP + 1]
  ld h, a
  ld de, 16
  add hl, de
  ldh a, [ROW]
  ld e, a
  ldh a, [ROW + 1]
  ld d, a
  ld a, l
  sub e
  ld a, h
  sbc a, d
  ld a, 1
  jr c, .more
  ld hl, SEEN
  ld a, [PAGE]
  add a, l
  ld l, a
  ld [hl], 1
  xor a
.more:
  ld [MORE], a
  call bar
  ld a, [MORE]
  or a
  ld de, TNEXT
  jr z, .foot
  ld de, TMORE
.foot:
  ld hl, 0
  call frame
.keys:
  call press
  ld b, a
  bit 3, b
  jr nz, .down
  bit 2, b
  jr nz, .up
  ld a, b
  and $11
  jr nz, .right
  bit 1, b
  jr nz, .left
  bit 5, b
  jr z, .keys
  jp menu
.down:
  ld a, [MORE]
  or a
  jr z, .keys
  ld a, [TOP]
  add a, 4
  ld [TOP], a
  jp nc, draw
  ld hl, TOP + 1
  inc [hl]
  jp draw
.up:
  ld a, [TOP]
  ld b, a
  ld a, [TOP + 1]
  or b
  jr z, .keys
  ld a, b
  sub 4
  ld [TOP], a
  jp nc, draw
  ld hl, TOP + 1
  dec [hl]
  jp draw
.right:
  ; the button A first goes down a page that has more
  bit 4, b
  jr z, .turn
  ld a, [MORE]
  or a
  jr nz, .down
.turn:
  ld hl, PAGE
  inc [hl]
  jp newpage
.left:
  ld a, [PAGE]
  or a
  jr z, .keys
  dec a
  ld [PAGE], a
  jp newpage

; ---- sign it ----
signpage:
  ld b, 0
  ld hl, SEEN
.look:
  ld a, [hl+]
  or a
  jr z, .missed
  inc b
  ld a, [NIX]
  cp b
  jr nc, .look
  ld hl, TREADY
  call ready
  ld a, 1
  jr .shown
.missed:
  push bc
  ld hl, TMISSED
  call puts
  pop bc
  ld a, b
  ld [IXNOW], a
  call small
  xor a
.shown:
  ld [MORE], a
  ld hl, TBARS
  ld de, TLEFT
  call frame
.keys:
  call press
  bit 1, a
  jr nz, .left
  ld b, a
  ld a, [MORE]
  or a
  jr z, .jump
  bit 7, b
  jp nz, signnow
  ldh a, [HELD]
  and $30
  cp $30
  jr nz, .keys
  jp signnow
.jump:
  bit 4, b
  jr z, .keys
  ld a, [IXNOW]
  ld [PAGE], a
  jp newpage
.left:
  ld a, [NIX]
  ld [PAGE], a
  jp newpage

; ---- a plain send, on one screen ----
; z if the message only sends SOL from this key: legacy, one signer, one step, the System program's Transfer with its two accounts,
; and no other account. Then the amount and the receiver are all there is to know.
plainsend:
  ld a, [VERSION]
  or a
  ret nz
  ld a, [NIX]
  cp 1
  ret nz
  ld a, [NSIGN]
  cp 1
  ret nz
  ld a, [NKEYS]
  cp 3
  ret nz
  xor a
  call open
  ld a, [PROG]
  cp 2                      ; neither of the two below
  ret nz
  call keyat
  call known
  cp 1
  ret nz
  ld bc, $020c
  call shape
  ret nz
  ld a, [ACCN]
  cp 2
  ret nz
  ld a, [ACCN + 1]
  or a
  ret nz
  call data
  ld a, [hl+]
  cp 2
  ret nz
  ld a, [hl+]
  or [hl]
  inc hl
  or [hl]
  ret nz
  xor a
  call accn
  or a
  ret nz
  ld a, 1
  call accn
  cp 1
  ret nz
  xor a
  call keyat
  ld de, PUBKEY
  call same32
  ld a, 0
  adc a, 0                  ; z only without carry
  ret

quick:
  call plain
  call gap
  ld hl, TSEND1
  call puts
  ld de, 4
  call sol
  call gap
  ld hl, TTO1
  call puts
  ld a, 1
  call account
  call gap
  ld hl, TQUICK
  call puts
  ld hl, TBARS
  ld de, TQKEYS
  call frame
.keys:
  call press
  bit 7, a
  jp nz, signnow
  bit 5, a
  jp nz, menu
  bit 0, a
  jp nz, review
  jr .keys

; ---- the screen ----
; An empty page with no title yet
plain:
  xor a
  ld [TOP], a
  ld [TOP + 1], a
  ldh [INK], a
  ld [READY + 1], a
  jp begin

; The title of an instruction's page: "2/3 Token program"
bar:
  xor a
  call place
  ld a, [PAGE]
  or a
  jr nz, .step
  ld hl, TWHOLE
  jp puts
.step:
  call small
  ld a, '/'
  call putc
  ld a, [NIX]
  call small
  ld a, ' '
  call putc
  ld a, [KNOWNOW]
  or a
  jp nz, nameof
  ld hl, TSTRANGE + 1
  jp puts

; Prints from the start of screen row a, in the bar's ink.
place:
  call rowat
  ld a, l
  ldh [CUR], a
  ld a, h
  ldh [CUR + 1], a
  xor a
  ldh [COL], a
  inc a
  ldh [VIS], a
  ldh [INK], a
  ret

; Puts text hl in the top row, unless hl is 0, and text de in the bottom one. Then shows it all.
frame:
  push de
  ld a, h
  or a
  jr z, .foot
  push hl
  xor a
  call place
  pop hl
  call puts
.foot:
  ld a, 17
  call place
  pop hl
  call puts
  ld hl, ATTR
  ld bc, 20
  ld d, 1
  call fill
  ld hl, ATTR + 340
  ld bc, 20
  ld d, 1
  call fill
; Copies the page to the map that doesn't show, then shows that one.
show:
  ld a, [MAP]
  xor 4
  ld [MAP], a
  add a, $98
  ld d, a
  ld e, 0
  ld hl, SHADOW
  ld c, 18
.three:
  call wait
  ld b, 3
.row:
  push bc
  xor a
  ldh [$4F], a
  push de
  push hl
  call twenty
  pop hl
  pop de
  push hl
  inc h
  inc h
  ld a, 1
  ldh [$4F], a
  call twenty
  pop hl
  ld bc, 20
  add hl, bc
  ld a, e
  add a, 12
  ld e, a
  jr nc, .same
  inc d
.same:
  pop bc
  dec c
  jr z, .done
  dec b
  jr nz, .row
  jr .three
.done:
  call wait
  ld a, [MAP]
  add a, a
  or $91
  ldh [$40], a
  ret
twenty:
  ld b, 20
.byte:
  ld a, [hl+]
  ld [de], a
  inc de
  dec b
  jr nz, .byte
  ret

wait:
  xor a
  ldh [$0F], a
  halt
  ret

; a = the buttons that went down since last time. Holding up or down repeats.
; 1 right, 2 left, 4 up, 8 down, $10 A, $20 B, $40 select, $80 start
press:
  call wait
; The same without waiting for the next picture
now:
  ld a, $20
  ldh [$00], a
  ldh a, [$00]
  ldh a, [$00]
  cpl
  and 15
  ld b, a
  ld a, $10
  ldh [$00], a
  ldh a, [$00]
  ldh a, [$00]
  ldh a, [$00]
  cpl
  and 15
  swap a
  or b
  ld b, a
  ld a, $30
  ldh [$00], a
  ldh a, [HELD]
  cpl
  and b
  ld c, a
  ld a, b
  ldh [HELD], a
  ld a, c
  ret

TBAR: db "Pocket Signer", 0
TBARS: db "Sign", 0
TSEND1: db 10, 3, "You send", 10, 1, 0
TTO1: db 3, "To", 10, 1, 0
TQUICK: db 3, "Press START to sign", 0
TQKEYS: db ">: details   B: stop", 0
TWHOLE: db "The whole thing", 0
TMENU: db 10, 6, "Pick a transaction", 10, 0
TPICK: db "A: read it", 0
TBACK: db "A: back", 0
TNEXT: db "A: next      B: stop", 0
TMORE: db "A: more below", 0
TLEFT: db "<: back", 0
TREFUSED: db 4, "REFUSED", 10, 1, "This isn't a valid", 10, "transaction.", 10, 0
TREADY: db 3, "You have seen all", 10, "of it.", 10, 1, "Press START to sign", 0
TMISSED: db 4, "Not yet.", 10, 1, "You haven't seen the", "end of page ", 0
WHYS: dw W1, W2, W3, W4, W5, W6, W7, W8, W9
W1: db "It ends too early.", 0
W2: db "A length is written", 10, "in a wrong way.", 0
W3: db "I don't know this", 10, "version.", 0
W4: db "Its signers don't", 10, "add up.", 0
W5: db "It uses an account", 10, "that isn't there.", 0
W6: db "It calls a program", 10, "that isn't there.", 0
W7: db "It is too big.", 0
W8: db "Something follows", 10, "its end.", 0
W9: db "It has an empty", 10, "lookup table.", 0
; Four colours each, 5 bits of red, green and blue. Letters use the first and the last.
COLORS:
dw $1420, $1420, $1420, $7FFF, $5D8F, $5D8F, $5D8F, $1420, $1420, $1420, $1420, $2BEA, $1420, $1420, $1420, $295F
dw $1420, $1420, $1420, $1F9F, $1420, $1420, $1420, $5AD6, $1420, $1420, $1420, $7E98, $1420, $1420, $1420, $7FFF
