// A small Game Boy Color emulator for the tests: the whole CPU, the background layer, the buttons and the timer.
// gb rom [-c cycles] [-w addr=hexbytes] [-k "frame:keys ..."] [-s frame:out.ppm] [-v every:dir] [-r addr:len] [-u addr] [-x]
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint8_t u8; typedef uint16_t u16; typedef uint64_t u64;
static u8 rom[1 << 20], vram[2][8192], wram[8][4096], hram[128], oam[160], io[128], ie, bgpal[64], frame[144][160][3];
static u8 a, f, b, c, d, e, h, l; static u16 sp, pc; static int ime, soon, halted, bank = 1, fast, line, dots, keys, divs, tim; static u64 cycles, frames; static long bad, saves; static char *dump;
static u8 pad(void) { u8 v = io[0] & 0x30, k = 15; if (!(v & 16)) k &= ~(keys & 15); if (!(v & 32)) k &= ~(keys >> 4); return 0xC0 | v | (k & 15); }
static u8 rd(u16 x) {
  if (x < 0x4000) return rom[x]; if (x < 0x8000) return rom[(x - 0x4000) + bank * 0x4000];
  if (x < 0xA000) { if ((io[0x41] & 3) == 3 && (io[0x40] & 128)) { bad++; return 255; } return vram[io[0x4F] & 1][x & 8191]; }
  if (x < 0xC000) return 255; if (x < 0xD000) return wram[0][x & 4095]; if (x < 0xE000) return wram[(io[0x70] & 7) ? io[0x70] & 7 : 1][x & 4095];
  if (x < 0xFE00) return rd(x - 0x2000); if (x < 0xFEA0) return oam[x & 255]; if (x < 0xFF00) return 255;
  if (x == 0xFF00) return pad(); if (x == 0xFF04) return divs >> 6; if (x == 0xFF44) return line; if (x == 0xFF4D) return fast << 7 | 0x7E | (io[0x4D] & 1);
  if (x == 0xFF69) return bgpal[io[0x68] & 63]; if (x < 0xFF80) return io[x & 127]; if (x < 0xFFFF) return hram[x & 127]; return ie;
}
static void wr(u16 x, u8 v) {
  if (x < 0x2000 || (x >= 0xA000 && x < 0xC000)) saves++; // it would open the cartridge's own memory, or write to it
  if (x < 0x8000) { if (x >= 0x2000 && x < 0x4000) bank = v ? v : 1; return; }
  if (x < 0xA000) { if ((io[0x41] & 3) == 3 && (io[0x40] & 128)) { bad++; return; } vram[io[0x4F] & 1][x & 8191] = v; return; }
  if (x < 0xC000) return; if (x < 0xD000) { wram[0][x & 4095] = v; return; } if (x < 0xE000) { wram[(io[0x70] & 7) ? io[0x70] & 7 : 1][x & 4095] = v; return; }
  if (x < 0xFE00) { wr(x - 0x2000, v); return; } if (x < 0xFEA0) { oam[x & 255] = v; return; } if (x < 0xFF00) return;
  if (x == 0xFFFF) { ie = v; return; } if (x >= 0xFF80) { hram[x & 127] = v; return; }
  if (x == 0xFF04) { divs = 0; return; } if (x == 0xFF44) return; if (x == 0xFF41) { io[0x41] = (io[0x41] & 7) | (v & 0x78); return; }
  if (x == 0xFF69) { if ((io[0x41] & 3) == 3 && (io[0x40] & 128)) bad++; bgpal[io[0x68] & 63] = v; if (io[0x68] & 128) io[0x68] = 128 | ((io[0x68] + 1) & 63); return; }
  if (x == 0xFF40 && !(v & 128)) { line = dots = 0; io[0x41] &= ~3; } io[x & 127] = v;
}
static void draw(int y) {
  int yy = (y + io[0x42]) & 255;
  for (int x = 0; x < 160; x++) {
    int xx = (x + io[0x43]) & 255, m = ((io[0x40] & 8) ? 0x1C00 : 0x1800) + yy / 8 * 32 + xx / 8; u8 t = vram[0][m], at = vram[1][m];
    int ty = at & 64 ? 7 - yy % 8 : yy % 8, tx = at & 32 ? xx % 8 : 7 - xx % 8, p = ((io[0x40] & 16) ? t * 16 : 0x1000 + (int8_t)t * 16) + ty * 2;
    int col = (vram[at >> 3 & 1][p] >> tx & 1) | (vram[at >> 3 & 1][p + 1] >> tx & 1) << 1, w = bgpal[(at & 7) * 8 + col * 2] | bgpal[(at & 7) * 8 + col * 2 + 1] << 8;
    for (int k = 0; k < 3; k++) { int v = w >> 5 * k & 31; frame[y][x][k] = v << 3 | v >> 2; }
  }
}
static void save(const char *p) { FILE *o = fopen(p, "wb"); fprintf(o, "P6 160 144 255\n"); fwrite(frame, 1, sizeof frame, o); fclose(o); }
static char *keyplan, *shot, *movie; static int every;
static void newframe(void) {
  frames++; char p[600];
  for (char *k = keyplan; k && *k;) { char *q; u64 n = strtoull(k, &q, 10); int v = strtol(q + 1, &q, 16); if (n == frames) keys = v; k = *q ? q + 1 : q; }
  if (shot) { char *q; u64 n = strtoull(shot, &q, 10); if (n == frames) save(q + 1); }
  if (movie && frames % every == 0) { snprintf(p, sizeof p, "%s/%06llu.ppm", movie, (unsigned long long)(frames / every)); save(p); }
}
static void tick(int m) { // m machine cycles
  cycles += m; divs = (divs + m) & 0x3FFF;
  if (io[7] & 4) { static const int per[4] = {256, 4, 16, 64}; tim += m; while (tim >= per[io[7] & 3]) { tim -= per[io[7] & 3]; if (!++io[5]) { io[5] = io[6]; io[15] |= 4; } } }
  if (!(io[0x40] & 128)) { static int off; off += fast ? m * 2 : m * 4; if (off >= 70224) { off -= 70224; newframe(); } return; }
  dots += fast ? m * 2 : m * 4;
  while (dots >= 456) { dots -= 456; if (line < 144) draw(line); if (++line == 144) { io[15] |= 1; newframe(); } if (line == 154) line = 0; if (line == io[0x45] && (io[0x41] & 64)) io[15] |= 2; }
  int mode = line >= 144 ? 1 : dots < 80 ? 2 : dots < 252 ? 3 : 0; io[0x41] = (io[0x41] & ~7) | mode | (line == io[0x45]) << 2;
}
static u8 R(int i) { switch (i) { case 0: return b; case 1: return c; case 2: return d; case 3: return e; case 4: return h; case 5: return l; case 6: return rd(h << 8 | l); default: return a; } }
static void W(int i, u8 v) { switch (i) { case 0: b = v; break; case 1: c = v; break; case 2: d = v; break; case 3: e = v; break; case 4: h = v; break; case 5: l = v; break; case 6: wr(h << 8 | l, v); break; default: a = v; } }
static u16 G(int i) { return i == 0 ? b << 8 | c : i == 1 ? d << 8 | e : i == 2 ? h << 8 | l : sp; }
static void S(int i, u16 v) { if (i == 0) b = v >> 8, c = v; else if (i == 1) d = v >> 8, e = v; else if (i == 2) h = v >> 8, l = v; else sp = v; }
static u8 im(void) { return rd(pc++); } static u16 im2(void) { u8 x = im(); return x | im() << 8; }
static void push(u16 v) { wr(--sp, v >> 8); wr(--sp, v); } static u16 pop(void) { u16 v = rd(sp++); return v | rd(sp++) << 8; }
static int cc(int i) { return i == 0 ? !(f & 128) : i == 1 ? !!(f & 128) : i == 2 ? !(f & 16) : !!(f & 16); }
static void fl(int z, int n, int hh, int k) { f = z << 7 | n << 6 | hh << 5 | k << 4; }
static void alu(int o, u8 v) {
  int k = f >> 4 & 1, r;
  switch (o) {
    case 0: k = 0; case 1: r = a + v + k; fl(!(r & 255), 0, (a & 15) + (v & 15) + k > 15, r > 255); a = r; break;
    case 2: case 7: k = 0; case 3: r = a - v - k; fl(!(r & 255), 1, (a & 15) - (v & 15) - k < 0, r < 0); if (o != 7) a = r; break;
    case 4: a &= v; fl(!a, 0, 1, 0); break; case 5: a ^= v; fl(!a, 0, 0, 0); break; case 6: a |= v; fl(!a, 0, 0, 0); break;
  }
}
static u8 rot(int o, u8 v) {
  int k = f >> 4 & 1, out; u8 r;
  switch (o) { case 0: out = v >> 7; r = v << 1 | out; break; case 1: out = v & 1; r = v >> 1 | out << 7; break; case 2: out = v >> 7; r = v << 1 | k; break; case 3: out = v & 1; r = v >> 1 | k << 7; break;
    case 4: out = v >> 7; r = v << 1; break; case 5: out = v & 1; r = v >> 1 | (v & 128); break; case 6: out = 0; r = v << 4 | v >> 4; break; default: out = v & 1; r = v >> 1; }
  fl(!r, 0, 0, out); return r;
}
static int step(void) { // returns machine cycles
  int irq = ie & io[15] & 31; if (irq) halted = 0; if (halted) return 1;
  if (ime && irq) { int i = __builtin_ctz(irq); ime = 0; io[15] &= ~(1 << i); push(pc); pc = 0x40 + 8 * i; return 5; }
  if (soon) { soon = 0; ime = 1; }
  u8 op = im(); int x = op >> 6, y = op >> 3 & 7, z = op & 7;
  if (x == 1) { if (op == 0x76) { halted = 1; return 1; } W(y, R(z)); return 1 + (y == 6 || z == 6); }
  if (x == 2) { alu(y, R(z)); return 1 + (z == 6); }
  if (x == 0) switch (z) {
    case 0: if (y >= 4) { int8_t o = im(); if (cc(y - 4)) { pc += o; return 3; } return 2; } if (y == 3) { int8_t o = im(); pc += o; return 3; }
      if (y == 1) { u16 n = im2(); wr(n, sp); wr(n + 1, sp >> 8); return 5; } if (y == 2) { im(); if (io[0x4D] & 1) { fast ^= 1; io[0x4D] = 0; } return 1; } return 1;
    case 1: if (y & 1) { int v = G(2), w = G(y >> 1), r = v + w; f = (f & 128) | ((v & 4095) + (w & 4095) > 4095) << 5 | (r > 65535) << 4; S(2, r); return 2; } S(y >> 1, im2()); return 3;
    case 2: { u16 p = y < 2 ? G(0) : y < 4 ? G(1) : G(2); if (y & 1) a = rd(p); else wr(p, a); if (y >= 6) S(2, p - 1); else if (y >= 4) S(2, p + 1); return 2; }
    case 3: S(y >> 1, G(y >> 1) + (y & 1 ? -1 : 1)); return 2;
    case 4: { u8 v = R(y) + 1; W(y, v); f = (f & 16) | (!v) << 7 | (!(v & 15)) << 5; return y == 6 ? 3 : 1; }
    case 5: { u8 v = R(y) - 1; W(y, v); f = (f & 16) | (!v) << 7 | 64 | ((v & 15) == 15) << 5; return y == 6 ? 3 : 1; }
    case 6: W(y, im()); return y == 6 ? 3 : 2;
    default: if (y < 4) { a = rot(y, a); f &= 16; return 1; }
      if (y == 4) { int k = f >> 4 & 1, j = 0; if (f & 64) { if (f & 32) j = 6; if (k) j |= 0x60; a -= j; } else { if ((f & 32) || (a & 15) > 9) j = 6; if (k || a > 0x99) j |= 0x60, k = 1; a += j; } f = (f & 64) | (!a) << 7 | k << 4; return 1; }
      if (y == 5) { a = ~a; f |= 0x60; return 1; } if (y == 6) { f = (f & 128) | 16; return 1; } f = (f & 128) | ((f & 16) ^ 16); return 1;
  }
  switch (z) {
    case 0: if (y < 4) { if (cc(y)) { pc = pop(); return 5; } return 2; } if (y == 4) { wr(0xFF00 | im(), a); return 3; } if (y == 6) { a = rd(0xFF00 | im()); return 3; }
      { u8 n = im(); u16 r = sp + (int8_t)n; fl(0, 0, (sp & 15) + (n & 15) > 15, (sp & 255) + n > 255); if (y == 5) { sp = r; return 4; } S(2, r); return 3; }
    case 1: if (!(y & 1)) { u16 v = pop(); if (y == 6) a = v >> 8, f = v & 0xF0; else S(y >> 1, v); return 3; }
      if (y == 1) { pc = pop(); return 4; } if (y == 3) { pc = pop(); ime = 1; return 4; } if (y == 5) { pc = G(2); return 1; } sp = G(2); return 2;
    case 2: if (y < 4) { u16 n = im2(); if (cc(y)) { pc = n; return 4; } return 3; } if (y == 4) { wr(0xFF00 | c, a); return 2; } if (y == 6) { a = rd(0xFF00 | c); return 2; } if (y == 5) { wr(im2(), a); return 4; } a = rd(im2()); return 4;
    case 3: if (y == 0) { pc = im2(); return 4; } if (y == 6) { ime = soon = 0; return 1; } if (y == 7) { soon = 1; return 1; }
      if (y == 1) { u8 o = im(); int k = o >> 6, i = o >> 3 & 7, r = o & 7, m = r == 6; u8 v = R(r); if (k == 0) { W(r, rot(i, v)); return m ? 4 : 2; } if (k == 1) { f = (f & 16) | 32 | (!(v >> i & 1)) << 7; return m ? 3 : 2; } W(r, k == 2 ? v & ~(1 << i) : v | 1 << i); return m ? 4 : 2; }
      break;
    case 4: if (y < 4) { u16 n = im2(); if (cc(y)) { push(pc); pc = n; return 6; } return 3; } break;
    case 5: if (!(y & 1)) { push(y == 6 ? a << 8 | f : G(y >> 1)); return 4; } if (y == 1) { u16 n = im2(); push(pc); pc = n; return 6; } break;
    case 6: alu(y, im()); return 2;
    case 7: push(pc); pc = y * 8; return 4;
  }
  fprintf(stderr, "bad opcode %02x at %04x\n", op, pc - 1); exit(3);
}
int main(int n, char **v) {
  u64 most = ~0ull; int until = -1, ra[16], rl[16], rn = 0; FILE *i = fopen(v[1], "rb"); if (!i || !fread(rom, 1, sizeof rom, i)) return 2; fclose(i);
  a = 0x11; f = 0x80; e = 8; h = 0x01; l = 0x4D; sp = 0xFFFE; pc = 0x100; io[0x40] = 0x91; io[0x47] = 0xFC; memset(bgpal, 255, 64);
  for (int k = 2; k + 1 < n; k += 2) { char *q, *x = v[k + 1]; switch (v[k][1]) {
    case 'c': most = strtoull(x, 0, 10); break; case 'u': until = strtol(x, 0, 16); break; case 'k': keyplan = x; break; case 's': shot = x; break;
    case 'v': every = strtol(x, &q, 10); movie = q + 1; break; case 'r': ra[rn] = strtol(x, &q, 16); rl[rn++] = strtol(q + 1, 0, 10); break; case 'p': pc = strtol(x, 0, 16); break; case 'd': dump = x; break; case 'f': { unsigned z = strtoul(x, 0, 10); u8 *m[] = {vram[0], wram[0], hram}; int s[] = {16384, 32768, 127}; for (int i = 0; i < 3; i++) for (int j = 0; j < s[i]; j++) m[i][j] = (z = z * 1103515245u + 12345u) >> 16; break; }
    case 'w': { int at = strtol(x, &q, 16); for (q++; *q; q += 2) { char t[3] = {q[0], q[1], 0}; wr(at++, strtol(t, 0, 16)); } } } }
  u64 last = 0; int now;
  while (cycles < most && pc != until) { now = step(); tick(now); last = cycles; }
  for (int k = 0; k < rn; k++) { for (int j = 0; j < rl[k]; j++) printf("%02x", rd(ra[k] + j)); printf("\n"); }
  if (dump) { FILE *o = fopen(dump, "wb"); fwrite(vram, 1, sizeof vram, o); fwrite(wram, 1, sizeof wram, o); fwrite(hram, 1, 127, o); u8 r[] = {a, b, c, d, e, h, l}; fwrite(r, 1, 7, o); fclose(o); }
  fprintf(stderr, "cycles %llu frames %llu fast %d pc %04x blocked vram writes %ld save writes %ld\n", (unsigned long long)last, (unsigned long long)frames, fast, pc, bad, saves); return pc == until || until < 0 ? 0 : 1;
}
