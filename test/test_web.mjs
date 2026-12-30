// The page's emulator must draw the same picture as tools/gb, and sign the same.
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { gameboy } from '../web/gb.js'
const rom = 'build/signer.gb', out = `${tmpdir()}/gb.ppm`
const plan = [[10, 16], [14, 0], [60, 1], [64, 0], ...Array.from({ length: 9 }, (_, i) => [[90 + i * 30, 16], [94 + i * 30, 0]]).flat(), [400, 128], [420, 0]]
for (const at of [5, 60, 150, 270, 399, 1000, 1950]) {
  execFileSync('tools/gb', [rom, '-c', String(at * 36000 + 400000), '-k', plan.map(p => `${p[0]}:${p[1].toString(16)}`).join(' '), '-s', `${at}:${out}`], { stdio: 'pipe' })
  const want = readFileSync(out).subarray(-160 * 144 * 3), gb = gameboy(readFileSync(rom))
  let k = 0
  for (let f = 1; f <= at; f++) { gb.frame(k); const p = plan.find(p => p[0] === f); if (p) k = p[1] }
  let wrong = 0
  for (let i = 0; i < 160 * 144; i++) for (let j = 0; j < 3; j++) wrong += gb.picture[i * 4 + j] !== want[i * 3 + j]
  if (wrong) throw new Error(`${wrong} differences in frame ${at}`)
}
console.log('7 pictures ok, from the menu to the signature')
