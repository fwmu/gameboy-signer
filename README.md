# Pocket Signer

A Solana transaction signer for the Game Boy Color, and so for the ModRetro Chromatic. It reads the whole transaction, shows
every account and every byte of it, and only then signs.

It started with [toly asking for one](https://x.com/toly/status/2138350766436094401).

## What works

- **Reading.** Legacy and version 0 messages. Anything malformed is refused: cut short, bytes after the end, lengths in a longer
  form than needed, accounts that aren't there, headers that don't add up.
- **Showing.** SOL transfers, new accounts, token transfers, approvals, burns, closes, authority changes, compute budget and memos
  in plain words. An approval or a change of owner is red. Below that, for every instruction: the program, all accounts in full with
  what may happen to them, and all the data. What it can't read, it says it can't.
- **Not before you've seen it.** It won't sign until you have been at the end of every page.
- **Signing.** Ed25519 with SHA-512, in about 25 seconds, on a CPU that has no instruction to multiply.

## What doesn't yet

- **It hasn't run on a real console**, only in emulators: a small one in `tools/gb.c`, and [PyBoy](https://github.com/Baekalfen/PyBoy).
- **The transactions are built in.** Getting one in and the signature out, over the link cable, comes next.
- **The key is a public test key** from RFC 8032. Never send anything to it. Keeping a real one needs more thought than this has had.
- **Only the bounds check comes from Lean so far.** The rest is 8-bit assembly that is tested against a second reader and a second
  signer, and not proven.
- An account that comes from an on-chain lookup table shows as its number, since only the chain knows its address.

## The part that Lean wrote

[toly's answer](https://x.com/toly/status/2138356365295034577) was to let Lean generate the assembly. `skip` is the first piece: ten bytes
that every length in a transaction goes through, and the place where the handwritten version had its worst bug.

- `lean/Cpu.lean` is a model of the CPU that runs bytes from memory. It has the six instructions that `skip` uses.
- `lean/Skip.lean` has the ten bytes and two theorems, for every pointer, every length and every end. If the bytes are there, it returns with
  the pointer just past them. If they aren't, it goes to the refusal. A third shows a length that the first version let through.
- CI has Lean print the bytes, and checks that the ROM has exactly those.

You still have to trust that the model matches the real CPU, that memory and the code are set up as `Ready` says, and Lean, with its compiler, since `bv_decide` uses that.

## Try it

Python 3 and a C compiler are all it takes. The assembler and the test emulator are in `tools`.

```sh
cc -O2 -w -o tools/gb tools/gb.c
python3 tools/build.py            # build/signer.gb, for any Game Boy Color emulator
python3 test/test_parse.py        # the same answer as tools/solana.py on thousands of good and spoiled messages
python3 test/test_sign.py         # all 64 bytes the same as the reference in test/ed25519.py
python3 test/test_parts.py        # SHA-512 and the reduction modulo L
python3 test/test_text.py         # addresses, amounts, and that each page shows all of its instruction
```

The comparison has already found one serious bug in the reader: a length near 65,535 wrapped round the 16-bit address
and passed the check for the end.

MIT licensed.
