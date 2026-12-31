notyours:
  call plain
  ld hl, TOTHER
  call puts
  ld hl, TWBAR
  ld de, TBACK
  call frame
.wait:
  call press
  and $F0
  jr z, .wait
  jp menu
TWORD: db " ", 10, 6, "Word ", 0
TOF12: db " of 12", 0
THOW: db 10, " ", 10, " ", 10, " ", 10, " ", 10, 6, "Up and down change", 10, "the yellow letter.", 10, "A takes it.", 0
TWBAR: db "Your 12 words", 0
TWKEYS: db "A: take it  B: undo", 0
TCHECK: db 3, "Checking", 10, " ", 10, 1, "Are these the words", 10, "of this key?", 0
TOTHER: db 4, "Not your words.", 10, " ", 10, 1, "They make another", 10, "key. Nothing was", 10, "signed, and what you", "typed is gone.", 0
TSALT: db "gameboy-signer/1 "
