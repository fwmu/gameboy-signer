; ---- after signing ----
; Clears all memory but SIG. The words were on the screen, so its memory goes too, and for that the screen has to be off.
clear:
  ldh a, [$44]
  cp 144
  jr nz, clear
  xor a
  ldh [$40], a
  jp wipe                   ; written and proven in Lean. It ends at $33F0, and nothing comes back from the stack
; What SIG says now: 0 is that you stopped, 1 and then only 0 that the words were others, and anything else is a signature.
wiped:
  ld sp, $D000
  call screen
  ld hl, SIG + 1
  ld b, 63
  xor a
.look:
  or [hl]
  inc hl
  dec b
  jr nz, .look
  or a
  jp nz, signed
  ld a, [SIG]
  or a
  jp z, menu
  jp notyours
