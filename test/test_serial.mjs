// The page's side of the cable, a Pico that speaks as pico/main.py does, and the Game Boy, all together.
import assert from 'node:assert/strict'
import { createPublicKey, randomBytes, verify } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { gameboy } from '../web/gb.js'
import { Cable } from '../web/cable.js'
const at = JSON.parse(readFileSync('build/signer.json')), rom = readFileSync('build/signer.gb'), me = rom.subarray(at.pubkey, at.pubkey + 32)
const key = createPublicKey({ key: { kty: 'OKP', crv: 'Ed25519', x: Buffer.from(me).toString('base64url') }, format: 'jwk' })
const message = () => Buffer.concat([Buffer.from([1, 0, 1, 3]), me, randomBytes(32), Buffer.alloc(32), randomBytes(32), Buffer.from([1, 2, 2, 0, 1, 12, 2, 0, 0, 0, 0, 202, 154, 59, 0, 0, 0, 0])])
const wait = (gb, n, k = 0) => { for (let i = 0; i < n; i++) gb.frame(k) }, tap = (gb, k, n = 12) => { wait(gb, 3, k); wait(gb, n) }
/** `chop` cuts what the Pico says into pieces, as USB does. `echo` is a Pico that says back what it gets. */
function pico(gb, { chop = 7, echo = false, spoil = -1 } = {}) {
  let out, sent = 0
  const say = t => { for (let i = 0; i < t.length; i += chop) out.enqueue(new TextEncoder().encode(t.slice(i, i + chop))) }
  return {
    readable: new ReadableStream({ start: c => { out = c } }),
    writable: new WritableStream({ write(bytes) {
      const line = new TextDecoder().decode(bytes).trim(); if (echo) say(line + '\r\n')
      if (line === '?') return say('pocket-signer 1\r\n')
      const back = line.slice(1).match(/../g).map(h => { const b = gb.swap(parseInt(h, 16) ^ (sent++ === spoil ? 4 : 0)); gb.run(3800); return b < 0 ? 255 : b })
      say('=' + Buffer.from(back).toString('hex') + '\r\n')
    } }),
  }
}
function open() { const gb = gameboy(rom); wait(gb, 60); for (let i = 0; i <= at.line; i++) tap(gb, 8); tap(gb, 16, 30); return gb }
for (const how of [{}, { chop: 1, echo: true }]) {
  const gb = open(), cable = new Cable(pico(gb, how)), m = message(); await cable.hello(); await cable.send(m); wait(gb, 30)
  let n = 0; assert.equal(await cable.signature(() => n++ < 8), undefined, 'nothing before START'); tap(gb, 128); wait(gb, 1900)
  n = 0; const s = await cable.signature(() => n++ < 8); assert.ok(s && verify(null, m, key, s))
}
{ // tried again and again until the Game Boy is ready, with a message whose bytes come back the same
  const gb = gameboy(rom); wait(gb, 60); for (let i = 0; i <= at.line; i++) tap(gb, 8); const cable = new Cable(pico(gb)), m = Buffer.alloc(200, 7)
  for (let i = 0; i < 2; i++) await assert.rejects(cable.send(m), /didn’t get it/); tap(gb, 16, 30); await cable.send(m); assert.ok(Buffer.from(gb.read(at.msg, 200)).equals(m)); assert.equal(gb.read(at.mlen, 1)[0], 200)
}
{ const gb = gameboy(rom); wait(gb, 60); await assert.rejects(new Cable(pico(gb)).send(message()), /waiting for the cable/) }
for (const spoil of [0, 20, 80]) { const gb = open(); await assert.rejects(new Cable(pico(gb, { spoil })).send(message()), /didn’t get it/) }
{ const dumb = { readable: new ReadableStream(), writable: new WritableStream() }; await assert.rejects(new Cable(dumb).ask('?', 50), /doesn’t answer/) }
console.log('page, Pico and Game Boy: in, signed, out. A bad wire and a Game Boy that is elsewhere are noticed.')
