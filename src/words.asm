; ---- the key comes from you, and goes away again ----
; This ROM has no secret in it, only the public key. You type 12 words, they make the key, it signs, and `wipe` clears every
; byte of memory but the signature. The words come from the BIP39 list, but this isn't BIP39: that takes 2,048 rounds, which is
; about 26 minutes here. So words from another wallet give another key, and these need to be random ones of their own.

SEED = $C0E0                ; 32 bytes, made from the words
WORDS = $C1D0               ; the 12 numbers
WORD = $C1E8                ; the word that shows, 0 to 2047
LETTER = $C1EA                ; which of its letters is being picked
COUNT = $C1EB               ; how many words there are already
REF = $C1EC                 ; a word to compare with
LIKE = $C1EE                ; how many of its first letters count

; hl = where word hl is, with its bank in
wordat:
  ld a, 4
  ld [$2000], a
  add hl, hl
  add hl, hl
  add hl, hl
  ld de, $4000
  add hl, de
  ret

; z if words hl and REF start with the same LIKE letters. Keeps hl.
alike:
  push hl
  call wordat
  push hl
  ld hl, REF
  ld a, [hl+]
  ld h, [hl]
  ld l, a
  call wordat
  pop de
  ld a, [LIKE]
  ld b, a
  inc b
.letter:
  dec b
  jr z, .done
  ld a, [de]
  inc de
  cp [hl]
  inc hl
  jr z, .letter
.done:
  ld a, 1
  ld [$2000], a
  pop hl
  ret

; hl = the first word that starts like word hl, in its first a letters
first:
  call setref
.back:
  ld a, h
  or l
  ret z
  dec hl
  call alike
  jr z, .back
  inc hl
  ret

; hl = the last one
last:
  call setref
.on:
  ld a, h
  cp 7
  jr nz, .more
  ld a, l
  inc a
  ret z
.more:
  inc hl
  call alike
  jr z, .on
  dec hl
  ret

setref:
  ld [LIKE], a
  ld a, l
  ld [REF], a
  ld a, h
  ld [REF + 1], a
  ret

shown:
  ld hl, WORD
  ld a, [hl+]
  ld h, [hl]
  ld l, a
  ld a, [LETTER]
  ret

; Prints the word: the letters that are picked, the one that you are picking, and the rest of a word that fits
theword:
  ld a, 5
  call place
  xor a
  ldh [INK], a
  ld a, ' '
  call putc
  call shown
  call wordat
  ld de, BUF
  ld b, 8
  call copy
  ld a, 1
  ld [$2000], a
  ld hl, BUF
  ld c, 0
.letter:
  ld a, [LETTER]
  cp c
  ld a, 5
  jr c, .ink
  ld a, 0
  jr nz, .ink
  ld a, 4
.ink:
  ldh [INK], a
  ld a, [hl+]
  or a
  jr nz, .some
  ld a, [LETTER]
  cp c
  jr nz, .blank
  ld a, '.'                 ; the word can end here
  jr .some
.blank:
  ld a, ' '
.some:
  call putc
  inc c
  ld a, c
  cp 9
  jr nz, .letter
  ret

askwords:
  xor a
  ld [COUNT], a
.fresh:
  xor a
  ld [WORD], a
  ld [WORD + 1], a
  ld [LETTER], a
.draw:
  call plain
  ld hl, TWORD
  call puts
  ld a, [COUNT]
  inc a
  call small
  ld hl, TOF12
  call puts
  ld hl, THOW
  call puts
  call theword
  ld hl, TWBAR
  ld de, TWKEYS
  call frame
  jr .keys
; Only the line with the word, on the map that shows. The whole screen would take so long that quick presses got lost.
.line:
  call theword
  call wait
  ld a, [MAP]
  add a, $98
  ld d, a
  ld e, 5 * 32
  ld hl, SHADOW + 5 * 20
  xor a
  ldh [$4F], a
  call twenty
  ld a, [MAP]
  add a, $98
  ld d, a
  ld e, 5 * 32
  ld hl, ATTR + 5 * 20
  ld a, 1
  ldh [$4F], a
  call twenty
.keys:
  call press
  bit 2, a
  jr nz, .up
  bit 3, a
  jr nz, .down
  ld b, a
  and $11
  jr nz, .pick
  ld a, b
  and $22
  jp nz, .back
  jr .keys

.up:
  ; the letter before, or round to the last one
  call shown
  inc a
  call first
  ld a, h
  or l
  jr z, .round
  dec hl
  call same
  jr z, .there
.round:
  call shown
  call last
.there:
  ld a, [LETTER]
  inc a
  call first
  jr .move
.down:
  call shown
  inc a
  call last
  ld a, h
  cp 7
  jr nz, .next
  ld a, l
  inc a
  jr z, .top
.next:
  inc hl
  call same
  jr z, .move
.top:
  call shown
  call first
.move:
  ld a, l
  ld [WORD], a
  ld a, h
  ld [WORD + 1], a
  jp .line

.pick:
  ; the only word that starts so is the one
  call shown
  inc a
  call last
  ld a, [WORD]
  cp l
  jr nz, .deeper
  ld a, [WORD + 1]
  cp h
  jr nz, .deeper
  ld a, [COUNT]
  add a, a
  add a, lo(WORDS)
  ld e, a
  ld d, hi(WORDS)
  ld a, l
  ld [de], a
  inc de
  ld a, h
  ld [de], a
  ld hl, COUNT
  inc [hl]
  ld a, [hl]
  cp 12
  jp nz, .fresh
  ret
.deeper:
  ld hl, LETTER
  inc [hl]
  jp .line

.back:
  ld hl, LETTER
  ld a, [hl]
  or a
  jr z, .word
  dec [hl]
  call shown
  inc a
  call first
  jr .move
.word:
  ld hl, COUNT
  ld a, [hl]
  or a
  jp z, forget              ; changed your mind: what is typed goes too
  dec [hl]
  jp .fresh

; z if word hl starts like the one that shows, up to the letter that is being picked. Keeps hl.
same:
  push hl
  call shown
  call setref
  pop hl
  jp alike

; SEED = the first half of SHA-512 of "gameboy-signer/1 " and the 12 words, with a space between them
makeseed:
  call shastart
  ld hl, TSALT
  ld bc, 17
  call shaadd
  ld c, 0
.word:
  push bc
  ld a, c
  add a, a
  add a, lo(WORDS)
  ld l, a
  ld h, hi(WORDS)
  ld a, [hl+]
  ld h, [hl]
  ld l, a
  call wordat
  ld de, BUF
  ld b, 8
  call copy
  ld a, 1
  ld [$2000], a
  ld hl, BUF
  ld b, 0
.long:
  ld a, [hl]
  or a
  jr z, .ends
  inc hl
  inc b
  ld a, b
  cp 8
  jr nz, .long
.ends:
  pop de                    ; e = which word
  push de
  ld a, e
  cp 11
  jr z, .full
  ld [hl], ' '
  inc b
.full:
  ld c, b
  ld b, 0
  ld hl, BUF
  call shaadd
  pop bc
  inc c
  ld a, c
  cp 12
  jr nz, .word
  ld de, WIDE
  call shaend
  ld hl, WIDE
  ld de, SEED
  ld b, 32
  jp copy

; z if SEED is the key of this ROM. Its public key goes to SIG.
mykey:
  call expand
  ld hl, WIDE
  ld bc, 64
  ld d, 0
  call fill
  ld hl, SECRET
  ld de, WIDE
  ld b, 32
  call copy
  ld de, RSCAL
  call reduce
  call basemul
  ld hl, SIG
  ld de, PUBKEY
  ld b, 32
  ld c, 0
.byte:
  ld a, [de]
  xor [hl]
  or c
  ld c, a
  inc de
  inc hl
  dec b
  jr nz, .byte
  ld a, c
  or a
  ret

signnow:
  call askwords
  call plain
  ld hl, TCHECK
  call puts
  ld hl, TWBAR
  ld de, TNOTHING
  call frame
  xor a
  ld [TICKS], a
  call makeseed
  call mykey
  jr nz, .other
  call signscreen
  call sign
  jp clear
.other:
  call nosig
  ld a, 1
  ld [SIG], a
  jp clear
forget:
  call nosig
  jp clear

nosig:
  ld hl, SIG
  ld bc, 64
  ld d, 0
  jp fill
