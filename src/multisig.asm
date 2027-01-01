; ---- a multisig ----
; The step that compares a proposal on chain with its own data, and stops everything if they differ. So its data is what gets approved.
; Whether that is a plain payment is for `fits` to say, which Lean wrote and proved.
check:
  ld bc, $02dd              ; two accounts, 221 bytes
  call shape
  jr nz, .unread
  call data
  ld de, sendform
  ld b, 221
  call fits
  jr nz, .unread
  ld hl, TCHECK
  call puts
  call data
  ld de, 72
  add hl, de
  ld bc, $0008
  call number
  ld hl, TDOES
  call puts
  ld de, 209
  call sol
  ld hl, TFROM
  call puts
  call data
  ld de, 94
  add hl, de
  call address
  ld hl, TTO
  call puts
  call data
  ld de, 126
  add hl, de
  call address
  jp everything
.unread:
  ld hl, TUNREAD
  call puts
  jp everything

; A vote in Squads only has the proposal's address in it. Is there a step here that says what it does?
squads:
  ld bc, $0309
  call shape
  jp nz, unknown
  call data
  ld de, APPROVE
  ld b, 9
.byte:
  ld a, [de]
  inc de
  cp [hl]
  inc hl
  jp nz, unknown
  dec b
  jr nz, .byte
  ld hl, TVOTE
  call puts
  ld hl, TPROPOSAL
  ld a, 2
  call field
  ld a, 2
  call accn
  ld [ASKED], a
  xor a
.step:
  push af
  call open
  ld a, [PROG]
  call keyat
  call known
  cp 9
  jr nz, .next
  ld a, [ACCN + 1]
  or a
  jr nz, .next
  ld a, [ACCN]
  cp 2
  jr nz, .next
  xor a
  call accn
  ld b, a
  ld a, [ASKED]
  cp b
  jr z, .found
.next:
  pop af
  inc a
  ld b, a
  ld a, [NIX]
  cp b
  ld a, b
  jr nz, .step
  ld hl, TBLIND
  call puts
  jr .back
.found:
  ld hl, TCHECKED
  call puts
  pop af
  inc a
  call small
  call nl
.back:
  ld a, [IXNOW]
  call open
  jp everything
APPROVE: db 144,37,164,136,188,216,42,248,0

; ---- words ----
TCHECK: db 3, "GO ON ONLY IF", 10, "PROPOSAL ", 1, 0
TDOES: db 10, 3, "DOES THIS: SEND", 10, 1, 0
TUNREAD: db 4, "A proposal, but I", 10, "can't read this one.", "Don't approve it", 10, "unless you can.", 10, 10, 0
TVOTE: db 3, "APPROVE A PROPOSAL", 10, 0
TPROPOSAL: db "Proposal", 10, 0
TBLIND: db 4, "It doesn't say what", 10, "the proposal does,", 10, "and nothing here", 10, "checks it.", 10, 0
TCHECKED: db 2, "Checked by step ", 0
