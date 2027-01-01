// Plays the other side of the link cable: sends transactions in, and takes signatures out.
import assert from 'node:assert/strict'
import { createPublicKey, randomBytes, verify } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { gameboy } from '../web/gb.js'
import { frame, Signature } from '../web/cable.js'
const at = JSON.parse(readFileSync('build/signer.json')), rom = readFileSync('build/signer.gb'), START = 128, A = 16, B = 32, DOWN = 8
const me = rom.subarray(at.pubkey, at.pubkey + 32), key = createPublicKey({ key: { kty: 'OKP', crv: 'Ed25519', x: Buffer.from(me).toString('base64url') }, format: 'jwk' })
const words = gb => { const t = gb.read(at.shadow, 360); return Array.from({ length: 18 }, (_, y) => Array.from(t.subarray(y * 20, y * 20 + 20), c => String.fromCharCode(c + 32)).join('')).join('\n') }
const wait = (gb, n, k = 0) => { for (let i = 0; i < n; i++) gb.frame(k) }, tap = (gb, k, n = 12) => { wait(gb, 3, k); wait(gb, n) }
const message = (sol, to = randomBytes(32)) => Buffer.concat([Buffer.from([1, 0, 1, 3]), me, to, Buffer.alloc(32), randomBytes(32), Buffer.from([1, 2, 2, 0, 1, 12, 2, 0, 0, 0]), u64(BigInt(Math.round(sol * 1e9)))])
const u64 = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(n); return b }
function open() { const gb = gameboy(rom); wait(gb, 60); for (let i = 0; i <= at.line; i++) tap(gb, DOWN); tap(gb, A, 30); return gb }
/** Sends bytes, one in each millisecond, and checks that each comes back. */
function send(gb, bytes, echo = true) { let was; for (const b of bytes) { const back = gb.swap(b); if (echo) { assert.notEqual(back, -1, 'it was not listening'); if (was !== undefined) assert.equal(back, was, 'the echo') } was = b; gb.run(2100) } }
const inside = gb => { const n = gb.read(at.mlen, 2); return Buffer.from(gb.read(at.msg, n[0] | n[1] << 8)) }
const same = (gb, m) => { wait(gb, 20); return inside(gb).equals(m) }
const waiting = gb => words(gb).startsWith('Link cable')
const ask = () => { let gb = open(); assert.ok(waiting(gb)); return gb }

{ // in, read, sign, out
  const gb = ask(), m = message(0.25); send(gb, frame(m)); wait(gb, 30); assert.ok(inside(gb).equals(m)); assert.ok(!waiting(gb))
  const s = new Signature(); for (let i = 0; i < 300; i++) { const b = gb.swap(0); if (b >= 0) s.take(b); gb.run(2100) } assert.equal(s.done, undefined, 'nothing may come out before START')
  tap(gb, START); let f = 0; while (!s.done && f++ < 4000) { for (let i = 0; i < 4; i++) { const b = gb.swap(0); if (b >= 0) s.take(b); gb.run(2100) } gb.frame(0) }
  assert.ok(s.done, 'no signature'); assert.ok(verify(null, m, key, s.done)); assert.deepEqual(Buffer.from(s.done), Buffer.from(gb.read(at.sig, 64)))
  tap(gb, A); assert.equal(gb.swap(0) >= 0 && gb.swap(0) >= 0 && gb.swap(0) >= 0, false, 'it stops in the menu'); console.log('a transaction in, its signature out, and it holds')
}
{ // every byte of a frame spoiled in turn, and then the right one
  const gb = ask(); let n = 0
  const long = frame(message(1)).length
  for (let i = 4; i < long; i += i < 8 || i > long - 9 ? 1 : 7) { const m = message(1), f = frame(m); f[i] ^= 1 << i % 8; send(gb, f, false); gb.run(3e6); wait(gb, 20); assert.ok(waiting(gb), `took a spoiled byte ${i}`); n++ }
  const m = message(2); send(gb, frame(m)); assert.ok(same(gb, m)); assert.ok(!waiting(gb)); console.log(`${n} spoiled ones refused, and the next good one taken`)
}
{ // lengths, noise before the start, and a start inside the noise
  for (const n of [0, 1168, 1169, 4096, 65535]) { const gb = ask(), f = frame(Buffer.alloc(8)); f[4] = n & 255; f[5] = n >> 8; const before = gb.read(at.msg, 4096); send(gb, f.subarray(0, 6), false); wait(gb, 20); assert.ok(waiting(gb)); assert.deepEqual(gb.read(at.msg, 4096), before) }
  const g0 = ask(), old = g0.read(0xd000, 4096); send(g0, Buffer.from('RAT1\0\0')); for (let i = 0; i < 6000; i++) { g0.swap(0x55); g0.run(2100) } assert.deepEqual(g0.read(0xd000, 4096), old, 'length 0 writes nothing')
  for (const noise of ['R', 'RA', 'RAT', 'RATRAT', 'RRARATRAT', randomBytes(50).map(b => b & 127 | 128)]) { const gb = ask(), m = message(3); send(gb, Buffer.concat([Buffer.from(noise), frame(m)])); assert.ok(same(gb, m), `after ${noise}`) }
  const big = Buffer.alloc(1167, 7), g2 = ask(); send(g2, frame(big)); wait(g2, 20); assert.ok(inside(g2).equals(big)); assert.ok(!waiting(g2)); console.log('lengths, noise and the longest message')
}
{ // the other side goes away half-way, and B leaves
  const gb = ask(), f = frame(message(4)); send(gb, f.subarray(0, 60)); wait(gb, 200); const m = message(5); send(gb, frame(m)); assert.ok(same(gb, m), 'a new one after a broken-off one')
  const g2 = ask(); tap(g2, B, 20); assert.equal(g2.swap(1) >= 0 && g2.swap(1) >= 0, false); tap(g2, A); const g3 = ask(); send(g3, f.subarray(0, 60)); tap(g3, B, 20); tap(g3, A, 20); send(g3, frame(m)); assert.ok(same(g3, m)); console.log('broken off, and B')
}
{ // what isn't a valid transaction is refused, as from anywhere else
  const gb = ask(), m = Buffer.concat([message(1), Buffer.from([0])]); send(gb, frame(m)); wait(gb, 20); const s = new Signature(); tap(gb, START); wait(gb, 1900)
  for (let i = 0; i < 300; i++) { const b = gb.swap(0); if (b >= 0) s.take(b); gb.run(2100) } assert.equal(s.done, undefined); console.log('an invalid one gets no signature')
}
