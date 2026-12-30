// A transaction that wants other people's signatures can be read, but there must be no way to sign it.
import { readFileSync } from 'node:fs'
import { gameboy } from '../web/gb.js'
const rom = new Uint8Array(readFileSync('build/signer.gb')), key = Buffer.from('d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a', 'hex')
function end(m, signers = 1) {
  const r = rom.slice(); r.set([m.length & 255, m.length >> 8], 0x6812); r.set(m, 0x6814)
  const gb = gameboy(r); let seen = ''
  const press = k => { for (let i = 0; i < 4; i++) gb.frame(k); for (let i = 0; i < 14; i++) gb.frame(0); seen += [...gb.read(0xc200, 360)].map(c => String.fromCharCode(c + 32)).join('') + '\n' }
  for (let i = 0; i < 40; i++) gb.frame(0)
  for (let i = 0; i < 4; i++) press(8)
  for (let i = 0; i < 12; i++) press(16)
  press(48); for (let i = 0; i < 2000; i++) gb.frame(0)
  press(0)
  return seen
}
const other = Buffer.alloc(32, 7), hash = Buffer.alloc(32, 9), system = Buffer.alloc(32), data = Buffer.from('02000000e803000000000000', 'hex')
const make = (head, keys, prog, accs) => Buffer.concat([Buffer.from([...head, keys.length]), ...keys, hash, Buffer.from([1, prog, 2, ...accs, 12]), data])
const wants = (m, text, not) => { const t = end(m); if (!t.includes(text) || t.includes(not)) throw new Error(`"${text}", not "${not}":\n${t.slice(-361).match(/.{20}/g).join('\n')}`) }
wants(make([1, 0, 1], [other, key, system], 2, [0, 1]), "It doesn't ask for", 'SIGNED')
wants(make([1, 0, 1], [key, other, system], 2, [0, 1]), 'SIGNED', "It doesn't ask for")
wants(make([2, 0, 1], [other, key, system], 2, [0, 1]), 'SIGNED', "It doesn't ask for")
console.log('it signs only what asks for its key')
