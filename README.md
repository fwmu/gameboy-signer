# Pocket Signer

**[Use it in your browser](https://ratsdk.fun/gameboy/)**: send, receive, or paste any transaction and read it.

A Solana transaction signer for the Game Boy Color, and so for the ModRetro Chromatic. It reads the whole transaction, shows
every account and every byte of it, and only then signs.

It started with [toly asking for one](https://x.com/toly/status/2138350766436094401).

## What works

- **Reading.** Legacy and version 0 messages. Anything malformed is refused: cut short, bytes after the end, lengths in a longer
  form than needed, accounts that aren't there, headers that don't add up.
- **Showing.** SOL transfers, new accounts, token transfers, approvals, burns, closes, authority changes, compute budget and memos
  in plain words. An approval or a change of owner is red. Below that, for every instruction: the program, all accounts in full with
  what may happen to them, and all the data. What it can't read, it says it can't.
- **Votes in a multisig.** When you approve a [Squads](https://squads.so) proposal, you sign its address, and nothing in the transaction says
  what it does. So the screen says: *It doesn't say what the proposal does, and nothing here checks it.* If the transaction also carries the
  proposal and has [Seen](https://github.com/fwmu/rat-sdk/tree/main/seen) compare it with the one on chain, the screen shows what the proposal
  does ("Send 5 SOL", from and to), and the vote only counts if that is true. It knows proposals that send SOL once. Any others it shows as bytes.
- **Not before you've seen it.** A plain SOL send from your own key is one screen, since the amount and the receiver are all there is to it.
  For anything else, it won't sign until you have been at the end of every page. It never signs what doesn't ask for its key.
- **Signing.** Ed25519 with SHA-512, in about 25 seconds, on a CPU that has no instruction to multiply.

- **The link cable, in emulators.** "From the link cable" takes a transaction in, and after you sign it, the signature goes out. A transaction
  that arrives damaged is refused. What comes in is read and shown like any other, and the cable can't sign or change anything.
  `src/cable.asm` has the format, and `web/cable.js` is the other side.

## What doesn't yet

- **It hasn't run on a real console**, only in emulators: a small one in `tools/gb.c`, and [PyBoy](https://github.com/Baekalfen/PyBoy).
- **The cable hasn't been tried with a real one.** `pico/` has the program for a Raspberry Pi Pico that goes in between, and how to wire it.
  It is tested against a model of the link port only.
- **The key in this repository's ROM is a public test key** from RFC 8032. Never send anything to it. The web page makes its own key, in your
  browser, and puts it in the ROM that you download from there.
- **Nobody has audited it.** Only use it with what you can afford to lose.
- **The reader isn't proven as a whole.** Its six routines are. Its main loop is tested and not proven, and so are the screens and the
  signing, which are 8-bit assembly.
- It refuses version 1 messages.
- An account that comes from an on-chain lookup table shows as its number, since only the chain knows its address.

## A key that is never stored

[toly's next idea](https://x.com/toly/status/2138718781224657150) was to keep the key out of the console's memory for good, with a proof.
`build/never-stored.gb` does that.

1. The ROM has only your public key. There is no secret in it to steal.
2. You read the transaction first, and then type your 12 words with the buttons.
3. It works out the public key of those words. If that isn't the one in the ROM, it signs nothing.
4. It signs. Then `wipe` sets the memory to 0, and only the 64 bytes of the signature stay. Stopping halfway does the same.

`wipe` is written in Lean, and `lean/Wipe.lean` proves what it leaves, for **any** state of the memory and registers before it: all 7 + 1 banks of
working memory, both banks of screen memory (the words were on the screen), the high memory and the stack are 0, and so is every register.
So it doesn't matter what the signing code left behind, which isn't proven itself.

What is tested and not proven: that nothing writes to the cartridge's save memory. The header asks for a cartridge without any, and
`test/test_words.py` counts the writes to it from the first button to the signature: 0.

What it doesn't do:

- **These aren't the words of another wallet.** BIP39 hashes them 2,048 times, which would take this CPU about 26 minutes. Here it is
  SHA-512 once, so the words must be random. 12 random ones from the list are 132 bits.
- While you type and sign, for a few minutes, the key is in memory. Someone who can read the memory at that moment has it.
- The model takes it that the screen is off, which the code before `wipe` sees to, and that no interrupt comes, since they are off.
- The words in this repository's ROM are public test words. Never send anything to them.

## The part that Lean wrote

[toly's answer](https://x.com/toly/status/2138356365295034577) was to let Lean generate the assembly. All of the reader comes from it now.

- `lean/Reader.lean` is the reader, as a Lean program. `lean/Asm.lean` turns it into bytes, and `lake exe emit asm` writes them to
  `src/reader.asm`. CI has Lean write them again, and fails if the ROM would get any others.
- `lean/Sm83.lean` is a model of the CPU. It fetches and decodes those same bytes.
- Proven for every message and every pointer into it: `getb` takes the next byte or refuses if there is none (`Getb.lean`), `compact` reads a
  length just as the rule in `Compact.lean` says, in its shortest form only, `skip` never goes past the end (`Skips.lean`),
  and `count` and `times32` add up without going round (`Counts.lean`).
- `fits` answers whether a multisig proposal is a plain SOL payment. `Fits.lean` proves that it says yes exactly when every fixed byte is the one
  in `sendForm`, a list in `Reader.lean` that you can read in a minute. Only then does the screen say "Send".
- `Proven.lean` ties the bytes in the proofs to the program in `Reader.lean`.

You still have to trust that the model matches the real CPU, that memory is set up as the theorems say, and Lean with its compiler,
since `bv_decide` and `native_decide` use that.

## Try it

Python 3 and a C compiler are all it takes. The assembler and the test emulator are in `tools`.

```sh
cc -O2 -w -o tools/gb tools/gb.c
python3 tools/build.py            # build/signer.gb, for any Game Boy Color emulator
python3 test/test_parse.py        # the same answer as tools/solana.py on thousands of good and spoiled messages
python3 test/test_sign.py         # all 64 bytes the same as the reference in test/ed25519.py
python3 test/test_words.py        # types 12 words, signs, and looks through all memory for what is left
python3 test/test_parts.py        # SHA-512 and the reduction modulo L
python3 test/test_multisig.py     # votes in Squads, and proposals with every fixed byte spoiled
node test/test_cable.mjs           # transactions in and signatures out over the link cable, damaged ones too
python3 test/test_text.py         # addresses, amounts, and that each page shows all of its instruction
```

The comparison has already found one serious bug in the reader: a length near 65,535 wrapped round the 16-bit address
and passed the check for the end.

MIT licensed.
