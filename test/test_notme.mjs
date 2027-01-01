// A transaction that wants other people's signatures can be read, but there must be no way to sign it.
import { readFileSync } from 'node:fs'
import { gameboy } from '../web/gb.js'
const at = JSON.parse(readFileSync('build/signer.json')), rom = new Uint8Array(readFileSync('build/signer.gb')), key = Buffer.from('d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a', 'hex')
function screens(m, keys) {
  const r = rom.slice(); r.set([m.length & 255, m.length >> 8], at.own + 18); r.set(m, at.own + 20)
  const gb = gameboy(r); let seen = ''
  const look = () => { seen += [...gb.read(0xc200, 360)].map(c => String.fromCharCode(c + 32)).join('') + '\n' }
  const press = k => { for (let i = 0; i < 4; i++) gb.frame(k); for (let i = 0; i < 14; i++) gb.frame(0); look() }
  for (let i = 0; i < 40; i++) gb.frame(0)
  for (let i = 0; i < at.line; i++) press(8)
  seen = ''
  for (const k of keys) press(k)
  for (let i = 0; i < 2000; i++) gb.frame(0)
  look()
  return seen
}
const A = 16, START = 128, RIGHT = 1
const check = (m, keys, text, not) => { const t = screens(m, keys); if (!t.includes(text) || t.includes(not)) throw new Error(`"${text}", not "${not}":\n${t.slice(-361).match(/.{20}/g).join('\n')}`) }
const wants = (m, text, not) => check(m, [A, RIGHT, ...Array(12).fill(A), START], text, not)
const other = Buffer.alloc(32, 7), hash = Buffer.alloc(32, 9), system = Buffer.alloc(32), data = Buffer.from('02000000e803000000000000', 'hex')
const make = (head, keys, prog, accs) => Buffer.concat([Buffer.from([...head, keys.length]), ...keys, hash, Buffer.from([1, prog, 2, ...accs, 12]), data])
wants(make([1, 0, 1], [other, key, system], 2, [0, 1]), "It doesn't ask for", 'SIGNED')
wants(make([1, 0, 1], [key, other, system], 2, [0, 1]), 'SIGNED', "It doesn't ask for")
wants(make([2, 0, 1], [other, key, system], 2, [0, 1]), 'SIGNED', "It doesn't ask for")

// The one-screen page is only for a plain send from this key, and START signs it. Everything else has to be read first.
const plain = make([1, 0, 1], [key, other, system], 2, [0, 1])
check(plain, [A, START], 'SIGNED', 'The whole thing')
const third = Buffer.alloc(32, 5), step = (prog, accs, d) => Buffer.concat([Buffer.from([prog, accs.length, ...accs, d.length]), d])
const steps = (head, keys, list, end = []) => Buffer.concat([Buffer.from([...head, keys.length]), ...keys, hash, Buffer.from([list.length]), ...list, Buffer.from(end)])
const own = [key, other, system], send = step(2, [0, 1], data)
for (const [why, m] of Object.entries({
  'two steps': steps([1, 0, 1], own, [send, send]),
  'another payer': steps([2, 0, 1], [other, key, system], [send]),
  'version 0': Buffer.concat([Buffer.from([128]), steps([1, 0, 1], own, [send], [0])]),
  'a fourth account': steps([1, 0, 1], [key, other, system, third], [send]),
  'an extra account in the step': steps([1, 0, 1], own, [step(2, [0, 1, 1], data)]),
  'from the other one': steps([1, 0, 1], own, [step(2, [1, 0], data)]),
  'to the program': steps([1, 0, 1], own, [step(2, [0, 2], data)]),
  'another program': steps([1, 0, 1], [key, other, third], [send]),
  'more data': steps([1, 0, 1], own, [step(2, [0, 1], Buffer.concat([data, Buffer.from([0])]))]),
  'another instruction': steps([1, 0, 1], own, [step(2, [0, 1], Buffer.concat([Buffer.from([3]), data.subarray(1)]))]),
  'a high byte in its number': steps([1, 0, 1], own, [step(2, [0, 1], Buffer.concat([Buffer.from([2, 0, 0, 1]), data.subarray(4)]))]),
})) try { check(m, [A, START], 'The whole thing', 'SIGNED'); check(m, [A], 'The whole thing', 'You send') } catch (e) { throw new Error(why + ': ' + e.message) }
console.log('it signs only what asks for its key, and only a plain send is on one screen')
