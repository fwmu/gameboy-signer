// What goes over the link cable: see src/cable.asm.
export function crc(bytes) {
  let c = 0xffff
  for (const b of bytes) { c ^= b << 8; for (let i = 0; i < 8; i++) c = (c << 1 ^ (c & 0x8000 ? 0x1021 : 0)) & 0xffff }
  return [c & 255, c >> 8]
}
/** A message, ready to send: one byte at a time, at least a millisecond apart. Each byte comes back with the next one. */
export function frame(message) {
  const body = [message.length & 255, message.length >> 8, ...message]
  return Uint8Array.from([82, 65, 84, 49, ...body, ...crc(body)])
}
/** Finds the signature in what the Game Boy sends. Check it with the public key as well. */
export class Signature {
  last = []
  take(byte) {
    this.last.push(byte); if (this.last.length > 70) this.last.shift()
    const l = this.last; if (l.length < 70 || l[0] !== 82 || l[1] !== 83 || l[2] !== 73 || l[3] !== 71) return
    const s = l.slice(4, 68), [lo, hi] = crc(s); if (l[68] === lo && l[69] === hi) this.done = Uint8Array.from(s)
  }
}
