// One Egg, One Legendary Breakfast — make.fun entry (program/v1).
//
// A deterministic program that paints a single 1024x1024 picture of a
// legendary breakfast built around ONE egg and plain kitchen ingredients,
// and writes it to /output/entry.png. No network, no randomness outside a
// fixed seed, no files read: every pixel is drawn by the code below with
// a tiny software rasteriser and a hand-rolled PNG encoder (node:zlib).
//
// The dish: "The One-Egg Sunrise" — one sunny-side-up egg, its yolk glossy
// like a rising sun, on golden sourdough, ringed by roasted tomato,
// sauteed mushrooms, crisp potato bites and toast soldiers, finished with
// chilli oil, chives and flaky salt; black coffee waiting beside the plate.

import { mkdirSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { deflateSync } from "node:zlib";

// ---------------------------------------------------------------------------
// Deterministic randomness: one fixed seed, so two runs are byte-identical.
// ---------------------------------------------------------------------------
function mulberry32(seed: number): () => number {
  let a = seed >>> 0;
  return () => {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
const rand = mulberry32(20261206);

type RGB = [number, number, number];
const lerp = (a: number, b: number, t: number): number => a + (b - a) * t;
const clamp = (v: number, lo: number, hi: number): number =>
  v < lo ? lo : v > hi ? hi : v;
const mix3 = (c0: RGB, c1: RGB, t: number): RGB => [
  lerp(c0[0], c1[0], t),
  lerp(c0[1], c1[1], t),
  lerp(c0[2], c1[2], t),
];

// ---------------------------------------------------------------------------
// Canvas: a float RGB buffer rendered at 2x, downsampled to 1024 at the end.
// ---------------------------------------------------------------------------
const SS = 2; // supersample factor
const W = 1024 * SS;
const H = 1024 * SS;
const buf = new Float32Array(W * H * 3);

function blendPx(x: number, y: number, c: RGB, a: number): void {
  const xi = x | 0;
  const yi = y | 0;
  if (xi < 0 || yi < 0 || xi >= W || yi >= H || a <= 0) return;
  const i = (yi * W + xi) * 3;
  const ia = 1 - a;
  buf[i] = c[0] * a + buf[i] * ia;
  buf[i + 1] = c[1] * a + buf[i + 1] * ia;
  buf[i + 2] = c[2] * a + buf[i + 2] * ia;
}

// Fill an ellipse; `paint(d, x, y)` returns [colour, alpha] for a pixel
// whose normalised radius is d (0 centre, 1 edge). Edge anti-aliasing is
// a ~1.5 render-pixel smooth band.
function ellipse(
  cx: number,
  cy: number,
  rx: number,
  ry: number,
  paint: (d: number, x: number, y: number) => [RGB, number],
): void {
  const edge = 1.5 / Math.min(rx, ry);
  const x0 = Math.max(0, Math.floor(cx - rx - 2));
  const x1 = Math.min(W - 1, Math.ceil(cx + rx + 2));
  const y0 = Math.max(0, Math.floor(cy - ry - 2));
  const y1 = Math.min(H - 1, Math.ceil(cy + ry + 2));
  for (let y = y0; y <= y1; y++) {
    const dy = (y + 0.5 - cy) / ry;
    for (let x = x0; x <= x1; x++) {
      const dx = (x + 0.5 - cx) / rx;
      const d = Math.sqrt(dx * dx + dy * dy);
      if (d > 1 + edge) continue;
      const cov = clamp((1 - d) / edge + 0.5, 0, 1);
      if (cov <= 0) continue;
      const [c, a] = paint(d, x, y);
      blendPx(x, y, c, a * cov);
    }
  }
}

function disc(cx: number, cy: number, r: number, c: RGB, a: number): void {
  ellipse(cx, cy, r, r, () => [c, a]);
}

// Solid ellipse with a radial gradient between stops [t, colour][].
function radialDisc(
  cx: number,
  cy: number,
  r: number,
  stops: [number, RGB][],
  alpha = 1,
): void {
  ellipse(cx, cy, r, r, (d) => {
    let t = clamp(d, 0, 1);
    let c = stops[stops.length - 1][1];
    for (let s = 0; s < stops.length - 1; s++) {
      if (t <= stops[s + 1][0]) {
        const f =
          (t - stops[s][0]) / (stops[s + 1][0] - stops[s][0] || 1);
        c = mix3(stops[s][1], stops[s + 1][1], clamp(f, 0, 1));
        break;
      }
    }
    return [c, alpha];
  });
}

// Axis-aligned rounded rectangle (fill only, with soft edge).
function rrect(
  x0: number,
  y0: number,
  x1: number,
  y1: number,
  r: number,
  c: RGB,
  a: number,
): void {
  const cx = (x0 + x1) / 2;
  const cy = (y0 + y1) / 2;
  const hx = (x1 - x0) / 2 - r;
  const hy = (y1 - y0) / 2 - r;
  const edge = 1.5;
  const ix0 = Math.max(0, Math.floor(x0) - 2);
  const ix1 = Math.min(W - 1, Math.ceil(x1) + 2);
  const iy0 = Math.max(0, Math.floor(y0) - 2);
  const iy1 = Math.min(H - 1, Math.ceil(y1) + 2);
  for (let y = iy0; y <= iy1; y++) {
    for (let x = ix0; x <= ix1; x++) {
      const qx = Math.max(Math.abs(x + 0.5 - cx) - hx, 0);
      const qy = Math.max(Math.abs(y + 0.5 - cy) - hy, 0);
      const d = Math.sqrt(qx * qx + qy * qy);
      const cov = clamp((r - d) / edge + 0.5, 0, 1);
      if (cov > 0) blendPx(x, y, c, a * cov);
    }
  }
}

// Filled polygon (even-odd scanline) with a flat colour.
function poly(pts: [number, number][], c: RGB, a: number): void {
  let minX = Infinity;
  let maxX = -Infinity;
  let minY = Infinity;
  let maxY = -Infinity;
  for (const [x, y] of pts) {
    minX = Math.min(minX, x);
    maxX = Math.max(maxX, x);
    minY = Math.min(minY, y);
    maxY = Math.max(maxY, y);
  }
  const y0 = Math.max(0, Math.floor(minY));
  const y1 = Math.min(H - 1, Math.ceil(maxY));
  for (let y = y0; y <= y1; y++) {
    const yc = y + 0.5;
    const xs: number[] = [];
    for (let i = 0; i < pts.length; i++) {
      const [x1, y1p] = pts[i];
      const [x2, y2p] = pts[(i + 1) % pts.length];
      if ((y1p <= yc && y2p > yc) || (y2p <= yc && y1p > yc)) {
        xs.push(x1 + ((yc - y1p) / (y2p - y1p)) * (x2 - x1));
      }
    }
    xs.sort((p, q) => p - q);
    for (let k = 0; k + 1 < xs.length; k += 2) {
      const xa = Math.max(0, Math.ceil(xs[k]));
      const xb = Math.min(W - 1, Math.floor(xs[k + 1]));
      for (let x = xa; x <= xb; x++) blendPx(x, y, c, a);
    }
  }
}

// Thick line as a chain of discs (round caps, smooth joins).
function thickLine(
  x0: number,
  y0: number,
  x1: number,
  y1: number,
  w: number,
  c: RGB,
  a: number,
): void {
  const len = Math.hypot(x1 - x0, y1 - y0);
  const steps = Math.max(1, Math.ceil(len / (w * 0.4)));
  for (let i = 0; i <= steps; i++) {
    const t = i / steps;
    disc(lerp(x0, x1, t), lerp(y0, y1, t), w / 2, c, a);
  }
}

// Soft drop shadow: concentric ellipses fading outwards.
function softShadow(
  cx: number,
  cy: number,
  rx: number,
  ry: number,
  layers = 16,
  maxA = 0.34,
): void {
  for (let i = layers; i >= 1; i--) {
    const f = i / layers;
    ellipse(cx, cy + 6, rx * (1 + 0.35 * (1 - f)), ry * (1 + 0.35 * (1 - f)), () => [
      [38, 20, 8] as RGB,
      maxA * 0.16 * f * f,
    ]);
  }
}

// Speckle texture inside an ellipse (seeded, deterministic).
function speckle(
  cx: number,
  cy: number,
  rx: number,
  ry: number,
  n: number,
  c: RGB,
  aMin: number,
  aMax: number,
  rMin: number,
  rMax: number,
): void {
  for (let i = 0; i < n; i++) {
    const ang = rand() * Math.PI * 2;
    const rr = Math.sqrt(rand());
    const x = cx + Math.cos(ang) * rr * rx;
    const y = cy + Math.sin(ang) * rr * ry;
    disc(x, y, lerp(rMin, rMax, rand()), c, lerp(aMin, aMax, rand()));
  }
}

// ---------------------------------------------------------------------------
// PNG encoder: 8-bit RGB, per-row filter choice, zlib level 9.
// ---------------------------------------------------------------------------
const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c >>> 0;
  }
  return t;
})();

function crc32(buf: Buffer): number {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

function chunk(type: string, data: Buffer): Buffer {
  const out = Buffer.alloc(12 + data.length);
  out.writeUInt32BE(data.length, 0);
  out.write(type, 4, "ascii");
  data.copy(out, 8);
  out.writeUInt32BE(crc32(out.subarray(4, 8 + data.length)), 8 + data.length);
  return out;
}

function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}

function encodePNG(rgb: Uint8Array, w: number, h: number): Buffer {
  const stride = w * 3;
  const raw = Buffer.alloc(h * (1 + stride));
  for (let y = 0; y < h; y++) {
    const row = rgb.subarray(y * stride, (y + 1) * stride);
    const prev = y > 0 ? rgb.subarray((y - 1) * stride, y * stride) : null;
    let best: Buffer | null = null;
    let bestScore = Infinity;
    for (let f = 0; f <= 4; f++) {
      const out = Buffer.alloc(1 + stride);
      out[0] = f;
      let score = 0;
      for (let x = 0; x < stride; x++) {
        const v = row[x];
        const a = x >= 3 ? row[x - 3] : 0;
        const b = prev ? prev[x] : 0;
        const c = prev && x >= 3 ? prev[x - 3] : 0;
        let pred = 0;
        if (f === 1) pred = a;
        else if (f === 2) pred = b;
        else if (f === 3) pred = (a + b) >> 1;
        else if (f === 4) pred = paeth(a, b, c);
        const d = (v - pred) & 0xff;
        out[1 + x] = d;
        score += d < 128 ? d : 256 - d;
      }
      if (score < bestScore) {
        bestScore = score;
        best = out;
      }
    }
    best!.copy(raw, y * (1 + stride));
  }
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(w, 0);
  ihdr.writeUInt32BE(h, 4);
  ihdr[8] = 8; // bit depth
  ihdr[9] = 2; // colour type RGB
  const idat = deflateSync(raw, { level: 9 });
  return Buffer.concat([
    Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]),
    chunk("IHDR", ihdr),
    chunk("IDAT", idat),
    chunk("IEND", Buffer.alloc(0)),
  ]);
}

// ---------------------------------------------------------------------------
// Tiny 5x7 bitmap font (capitals, digits, few marks) for the menu card.
// ---------------------------------------------------------------------------
const FONT: Record<string, string[]> = {
  A: ["01110", "10001", "10001", "11111", "10001", "10001", "10001"],
  B: ["11110", "10001", "10001", "11110", "10001", "10001", "11110"],
  C: ["01110", "10001", "10000", "10000", "10000", "10001", "01110"],
  D: ["11110", "10001", "10001", "10001", "10001", "10001", "11110"],
  E: ["11111", "10000", "10000", "11110", "10000", "10000", "11111"],
  F: ["11111", "10000", "10000", "11110", "10000", "10000", "10000"],
  G: ["01110", "10001", "10000", "10111", "10001", "10001", "01111"],
  H: ["10001", "10001", "10001", "11111", "10001", "10001", "10001"],
  I: ["01110", "00100", "00100", "00100", "00100", "00100", "01110"],
  K: ["10001", "10010", "10100", "11000", "10100", "10010", "10001"],
  L: ["10000", "10000", "10000", "10000", "10000", "10000", "11111"],
  M: ["10001", "11011", "10101", "10101", "10001", "10001", "10001"],
  N: ["10001", "11001", "10101", "10011", "10001", "10001", "10001"],
  O: ["01110", "10001", "10001", "10001", "10001", "10001", "01110"],
  P: ["11110", "10001", "10001", "11110", "10000", "10000", "10000"],
  R: ["11110", "10001", "10001", "11110", "10100", "10010", "10001"],
  S: ["01111", "10000", "10000", "01110", "00001", "00001", "11110"],
  T: ["11111", "00100", "00100", "00100", "00100", "00100", "00100"],
  U: ["10001", "10001", "10001", "10001", "10001", "10001", "01110"],
  V: ["10001", "10001", "10001", "10001", "10001", "01010", "00100"],
  Y: ["10001", "10001", "01010", "00100", "00100", "00100", "00100"],
  ",": ["00000", "00000", "00000", "00000", "00100", "00100", "01000"],
  ".": ["00000", "00000", "00000", "00000", "00000", "00110", "00110"],
  "·": ["00000", "00000", "00110", "00110", "00000", "00000", "00000"],
  "-": ["00000", "00000", "00000", "01110", "00000", "00000", "00000"],
  " ": ["00000", "00000", "00000", "00000", "00000", "00000", "00000"],
};

function textWidth(s: string, scale: number): number {
  return s.length * 6 * scale - scale;
}

function drawText(
  cx: number,
  y: number,
  s: string,
  scale: number,
  c: RGB,
  a: number,
): void {
  let x = cx - textWidth(s, scale) / 2;
  for (const ch of s) {
    const g = FONT[ch] ?? FONT[" "];
    for (let r = 0; r < 7; r++) {
      for (let col = 0; col < 5; col++) {
        if (g[r][col] === "1") {
          for (let dy = 0; dy < scale; dy++) {
            for (let dx = 0; dx < scale; dx++) {
              blendPx(x + col * scale + dx, y + r * scale + dy, c, a);
            }
          }
        }
      }
    }
    x += 6 * scale;
  }
}

// ---------------------------------------------------------------------------
// The scene. All coordinates are render pixels (2048 x 2048); divide by 2
// for the final 1024 x 1024 image. Plate centre (1024, 910), radius 670.
// ---------------------------------------------------------------------------
const U = SS;

function arcLine(
  cx: number,
  cy: number,
  rx: number,
  ry: number,
  a0: number,
  a1: number,
  w: number,
  c: RGB,
  a: number,
): void {
  const steps = 26;
  let px = cx + Math.cos(a0) * rx;
  let py = cy + Math.sin(a0) * ry;
  for (let i = 1; i <= steps; i++) {
    const t = a0 + ((a1 - a0) * i) / steps;
    const x = cx + Math.cos(t) * rx;
    const y = cy + Math.sin(t) * ry;
    thickLine(px, py, x, y, w, c, a);
    px = x;
    py = y;
  }
}

function drawTable(): void {
  // Warm walnut planks, horizontal, with grain streaks and plank gaps.
  const plankH = H / 6;
  for (let p = 0; p < 6; p++) {
    const base: RGB = [
      118 + (p % 2) * 10 + rand() * 8,
      76 + (p % 2) * 6 + rand() * 6,
      44 + rand() * 5,
    ];
    for (let y = Math.floor(p * plankH); y < (p + 1) * plankH; y++) {
      for (let x = 0; x < W; x++) blendPx(x, y, base, 1);
    }
    // Grain: long wavy darker streaks.
    for (let g = 0; g < 26; g++) {
      const gy = p * plankH + rand() * plankH;
      const dark: RGB = [58 + rand() * 14, 36 + rand() * 10, 20 + rand() * 6];
      let px = -20;
      let py = gy;
      for (let seg = 0; seg < 14; seg++) {
        const nx = px + 160 + rand() * 60;
        const ny = gy + (rand() - 0.5) * 26;
        thickLine(px, py, nx, ny, 2 + rand() * 3, dark, 0.16 + rand() * 0.14);
        px = nx;
        py = ny;
      }
    }
    // Plank gap.
    for (let x = 0; x < W; x++) blendPx(x, Math.floor((p + 1) * plankH) - 1, [40, 24, 12], 0.55);
  }
  // Warm morning light from the top-left.
  radialDisc(240, 180, 1500, [[0, [255, 214, 150]], [1, [255, 214, 150]]], 0.16);
}

function drawNapkin(): void {
  // Cream linen, bottom-left, folded corner peeking under the plate.
  poly(
    [[40, 1560], [760, 1380], [980, 2048], [40, 2048]],
    [238, 228, 205],
    1,
  );
  poly(
    [[40, 1560], [760, 1380], [820, 1470], [40, 1660]],
    [228, 216, 188],
    1,
  );
  thickLine(60, 1590, 760, 1415, 5, [203, 190, 160], 0.8);
  // Weave speckle.
  for (let i = 0; i < 500; i++) {
    const x = 60 + rand() * 700;
    const y = 1500 + rand() * 500;
    if (x + y < 2350) disc(x, y, 1.5, [210, 198, 168], 0.25);
  }
}

function drawFork(): void {
  const steel: RGB = [185, 190, 196];
  const dark: RGB = [140, 145, 152];
  // Handle running down-left off the napkin edge.
  thickLine(430, 1560, 210, 1900, 26, steel, 1);
  thickLine(424, 1562, 214, 1890, 10, [210, 214, 220], 0.7);
  // Neck + head.
  poly([[400, 1500], [470, 1520], [440, 1600], [380, 1580]], steel, 1);
  for (let t = 0; t < 4; t++) {
    thickLine(392 + t * 20, 1508, 360 + t * 20, 1410, 9, steel, 1);
    thickLine(392 + t * 20, 1508, 360 + t * 20, 1410, 3, dark, 0.4);
  }
}

function drawPlate(): void {
  softShadow(1024, 950, 690, 660, 18, 0.4);
  radialDisc(1024, 910, 672, [
    [0, [253, 251, 245]],
    [0.82, [247, 243, 232]],
    [1, [228, 220, 203]],
  ]);
  // Rim shadow ring, then the well.
  ellipse(1024, 910, 606, 606, () => [[120, 110, 95], 0.16]);
  radialDisc(1024, 910, 590, [
    [0, [252, 250, 244]],
    [1, [240, 234, 220]],
  ]);
  // Gloss arc, top-left of the rim.
  arcLine(1024, 910, 620, 620, Math.PI * 1.05, Math.PI * 1.45, 14, [255, 255, 255], 0.5);
  arcLine(1024, 910, 560, 560, Math.PI * 1.1, Math.PI * 1.4, 8, [255, 255, 255], 0.35);
}

function drawToast(): void {
  // Golden sourdough round under the egg; crust darkens toward the edge.
  ellipse(1024, 980, 500, 360, (d) => {
    const t = clamp(d, 0, 1);
    const c =
      t < 0.82
        ? mix3([242, 208, 154], [233, 190, 128], t / 0.82)
        : mix3([233, 190, 128], [168, 108, 52], (t - 0.82) / 0.18);
    return [c, 1];
  });
  // Crumb speckle + a few toasted blisters.
  speckle(1024, 980, 460, 320, 700, [185, 130, 66], 0.12, 0.3, 2, 5);
  speckle(1024, 980, 460, 320, 260, [255, 240, 205], 0.15, 0.35, 2, 4);
  for (let i = 0; i < 9; i++) {
    const ang = rand() * Math.PI * 2;
    const rr = 0.55 + rand() * 0.3;
    disc(
      1024 + Math.cos(ang) * rr * 460,
      980 + Math.sin(ang) * rr * 320,
      8 + rand() * 14,
      [146, 92, 38],
      0.35,
    );
  }
}

function drawEgg(): void {
  // Soft shadow of the white on the toast.
  const lobes: [number, number, number, number][] = [
    [1000, 880, 330, 255],
    [760, 990, 155, 120],
    [1290, 970, 165, 130],
    [1060, 700, 175, 115],
    [870, 760, 135, 100],
  ];
  for (const [cx, cy, rx, ry] of lobes) {
    ellipse(cx, cy + 14, rx, ry, () => [[120, 80, 30], 0.12]);
  }
  // The white: barely-there cream, edges catching the heat.
  for (const [cx, cy, rx, ry] of lobes) {
    ellipse(cx, cy, rx, ry, (d) => {
      const edge = d > 0.86 ? lerp(0, 1, (d - 0.86) / 0.14) : 0;
      const c = mix3([255, 253, 244], [238, 214, 170], edge * 0.7);
      return [c, 0.97];
    });
  }
  // Lacy crisped freckles near the white's edge.
  for (let i = 0; i < 130; i++) {
    const ang = rand() * Math.PI * 2;
    const rr = 0.82 + rand() * 0.2;
    disc(
      1000 + Math.cos(ang) * rr * 330,
      880 + Math.sin(ang) * rr * 255,
      2 + rand() * 5,
      [196, 138, 62],
      0.25 + rand() * 0.4,
    );
  }
  // The yolk: a glossy rising sun.
  radialDisc(990, 850, 172, [
    [0, [255, 176, 66]],
    [0.55, [247, 150, 32]],
    [0.85, [232, 124, 18]],
    [1, [214, 104, 10]],
  ]);
  // Dome shading at the yolk's base + specular gloss.
  arcLine(990, 850, 150, 150, Math.PI * 0.15, Math.PI * 0.85, 26, [196, 92, 8], 0.3);
  ellipse(925, 785, 62, 34, () => [[255, 244, 214], 0.9]);
  disc(905, 770, 12, [255, 252, 238], 0.95);
  // A slow drip of yolk escaping toward the toast.
  ellipse(1150, 1010, 46, 26, () => [[244, 148, 30], 0.95]);
  disc(1130, 1000, 10, [255, 226, 150], 0.8);
}

function drawTomato(cx: number, cy: number, r: number): void {
  radialDisc(cx, cy, r, [
    [0, [226, 92, 54]],
    [0.7, [207, 62, 32]],
    [1, [172, 44, 20]],
  ]);
  radialDisc(cx, cy, r * 0.72, [
    [0, [238, 120, 78]],
    [1, [214, 82, 44]],
  ]);
  // Segments + seeds.
  for (let k = 0; k < 5; k++) {
    const a = (k / 5) * Math.PI * 2 + 0.4;
    thickLine(
      cx,
      cy,
      cx + Math.cos(a) * r * 0.66,
      cy + Math.sin(a) * r * 0.66,
      5,
      [178, 52, 26],
      0.55,
    );
  }
  for (let k = 0; k < 5; k++) {
    const a = (k / 5) * Math.PI * 2 + 0.9;
    ellipse(
      cx + Math.cos(a) * r * 0.4,
      cy + Math.sin(a) * r * 0.4,
      12,
      7,
      () => [[244, 196, 150], 0.85],
    );
  }
  // Roast char + gloss.
  for (let i = 0; i < 6; i++) {
    disc(cx + (rand() - 0.5) * r, cy + (rand() - 0.5) * r, 4 + rand() * 8, [90, 26, 12], 0.5);
  }
  ellipse(cx - r * 0.3, cy - r * 0.35, r * 0.28, r * 0.16, () => [[255, 200, 160], 0.5]);
}

function drawMushroom(cx: number, cy: number, r: number, tilt: number): void {
  // Sauteed mushroom slice: a flattened cap, dark gills, a pale stem.
  ellipse(cx, cy, r, r * 0.82, (d) => {
    const t = clamp(d, 0, 1);
    return [mix3([222, 188, 140], [148, 106, 64], t), 1];
  });
  for (let k = 0; k < 4; k++) {
    arcLine(
      cx,
      cy,
      r * (0.3 + k * 0.16),
      r * (0.3 + k * 0.16) * 0.82,
      tilt,
      tilt + Math.PI * 0.9,
      5,
      [104, 72, 40],
      0.8,
    );
  }
  ellipse(cx + r * 0.1, cy - r * 0.25, r * 0.3, r * 0.16, () => [[238, 214, 178], 0.5]);
  rrect(cx - r * 0.16, cy + r * 0.45, cx + r * 0.16, cy + r * 1.05, 10, [232, 208, 172], 1);
}

function drawHashBite(x: number, y: number, w: number, h: number): void {
  rrect(x, y, x + w, y + h, 18, [196, 132, 52], 1);
  rrect(x + 8, y + 8, x + w - 8, y + h - 8, 12, [222, 164, 84], 1);
  speckle(x + w / 2, y + h / 2, w / 2.4, h / 2.4, 26, [150, 96, 32], 0.2, 0.45, 2, 5);
  speckle(x + w / 2, y + h / 2, w / 2.4, h / 2.4, 14, [250, 214, 140], 0.25, 0.5, 2, 4);
}

function drawToastSoldier(x0: number, y0: number, x1: number, y1: number, w: number): void {
  const dx = x1 - x0;
  const dy = y1 - y0;
  const len = Math.hypot(dx, dy);
  const nx = (-dy / len) * (w / 2);
  const ny = (dx / len) * (w / 2);
  poly(
    [
      [x0 + nx, y0 + ny],
      [x1 + nx, y1 + ny],
      [x1 - nx, y1 - ny],
      [x0 - nx, y0 - ny],
    ],
    [150, 96, 40],
    1,
  );
  poly(
    [
      [x0 + nx * 0.8, y0 + ny * 0.8],
      [x1 + nx * 0.8, y1 + ny * 0.8],
      [x1 - nx * 0.8, y1 - ny * 0.8],
      [x0 - nx * 0.8, y0 - ny * 0.8],
    ],
    [238, 200, 138],
    1,
  );
  // Toasted crumb + a golden edge on the cut face.
  for (let i = 0; i < 14; i++) {
    const t = rand();
    disc(
      lerp(x0, x1, t) + (rand() - 0.5) * w * 0.6,
      lerp(y0, y1, t) + (rand() - 0.5) * w * 0.6,
      2 + rand() * 4,
      [190, 138, 70],
      0.35,
    );
  }
}

function drawDrizzleAndSeasoning(): void {
  // Chilli-oil drizzle: a wavy trail over the toast and the egg's edge,
  // never a ring around the yolk.
  const drizzle = (pts: [number, number][], w: number, c: RGB, a: number) => {
    for (let i = 0; i + 1 < pts.length; i++) {
      thickLine(pts[i][0], pts[i][1], pts[i + 1][0], pts[i + 1][1], w, c, a);
    }
  };
  const wave: [number, number][] = [];
  for (let i = 0; i <= 24; i++) {
    const t = i / 24;
    wave.push([
      640 + t * 760,
      1180 + Math.sin(t * 9) * 46 - t * 60,
    ]);
  }
  drizzle(wave, 9, [178, 38, 12], 0.85);
  drizzle(wave, 3, [255, 120, 70], 0.35);
  const zig: [number, number][] = [
    [860, 700],
    [920, 760],
    [980, 710],
    [1050, 770],
    [1120, 720],
  ];
  drizzle(zig, 8, [196, 52, 18], 0.85);
  for (const [x, y, r] of [
    [760, 1120, 12],
    [1330, 760, 10],
    [1180, 1230, 13],
    [880, 690, 9],
  ] as [number, number, number][]) {
    disc(x, y, r, [178, 38, 12], 0.9);
    disc(x - 3, y - 3, r * 0.3, [255, 150, 100], 0.7);
  }
  // Chives.
  for (let i = 0; i < 16; i++) {
    const x = 700 + rand() * 680;
    const y = 640 + rand() * 640;
    const a = rand() * Math.PI;
    thickLine(x, y, x + Math.cos(a) * 26, y + Math.sin(a) * 26, 7, [58, 118, 38], 0.95);
  }
  // Flaky salt + cracked pepper.
  for (let i = 0; i < 26; i++) {
    disc(720 + rand() * 640, 660 + rand() * 620, 2.5 + rand() * 3, [255, 255, 250], 0.9);
  }
  for (let i = 0; i < 18; i++) {
    disc(720 + rand() * 640, 660 + rand() * 620, 2 + rand() * 2.5, [40, 26, 16], 0.85);
  }
}

function drawCoffee(): void {
  softShadow(1760, 360, 165, 150, 12, 0.35);
  radialDisc(1760, 360, 158, [
    [0, [246, 240, 226]],
    [1, [214, 204, 184]],
  ]);
  // Cup: deep teal, seen from above.
  radialDisc(1760, 330, 118, [
    [0, [64, 104, 112]],
    [0.8, [48, 84, 92]],
    [1, [34, 62, 70]],
  ]);
  radialDisc(1760, 330, 88, [
    [0, [58, 32, 20]],
    [0.7, [36, 20, 12]],
    [1, [24, 14, 8]],
  ]);
  // Crema swirl.
  arcLine(1760, 330, 52, 52, 0.3, 3.6, 7, [198, 152, 104], 0.85);
  arcLine(1760, 330, 28, 28, 2.2, 5.4, 6, [214, 172, 120], 0.8);
  // Handle (crescent at the cup's right).
  disc(1892, 330, 42, [48, 84, 92], 1);
  disc(1892, 330, 24, [110, 74, 44], 1);
  // Cup gloss.
  ellipse(1700, 270, 40, 20, () => [[255, 255, 255], 0.35]);
}

function drawSteam(): void {
  // Three soft wisps rising off the hot egg.
  const bases: [number, number][] = [
    [880, 640],
    [1010, 600],
    [1140, 650],
  ];
  for (const [bx, by] of bases) {
    for (let s = 0; s < 26; s++) {
      const t = s / 26;
      const y = by - t * 260;
      const x = bx + Math.sin(t * 7 + bx * 0.01) * 34 * t;
      disc(x, y, 16 + t * 32, [255, 250, 240], 0.13 * (1 - t * 0.5));
    }
  }
}

function drawMenuCard(): void {
  softShadow(1024, 1852, 480, 60, 10, 0.3);
  rrect(556, 1788, 1492, 1936, 26, [214, 178, 110], 1);
  rrect(566, 1798, 1482, 1926, 20, [246, 239, 220], 1);
  drawText(1024, 1830, "ONE EGG, ONE LEGENDARY BREAKFAST", 4, [90, 58, 26], 0.95);
  drawText(
    1024,
    1886,
    "SUNNY-SIDE-UP · SOURDOUGH · TOMATO · MUSHROOM · CHILLI OIL",
    2,
    [122, 88, 48],
    0.95,
  );
}

// ---------------------------------------------------------------------------
// Compose, finish and write the entry image.
// ---------------------------------------------------------------------------
function main(): void {
  drawTable();
  drawNapkin();
  drawFork();
  drawPlate();
  drawToast();
  drawEgg();
  drawTomato(1430, 1070, 108);
  drawTomato(1330, 800, 92);
  drawMushroom(640, 1160, 96, 0.4);
  drawMushroom(700, 900, 78, 2.2);
  drawMushroom(560, 990, 68, 4.0);
  drawHashBite(880, 1300, 130, 100);
  drawHashBite(1050, 1340, 120, 96);
  drawHashBite(1210, 1290, 126, 100);
  drawHashBite(740, 1340, 118, 92);
  drawToastSoldier(1250, 560, 1390, 750, 92);
  drawToastSoldier(1360, 580, 1470, 770, 84);
  drawDrizzleAndSeasoning();
  drawCoffee();
  drawSteam();
  drawMenuCard();

  // Downsample 2x -> 1024x1024, then warm light + vignette.
  const out = new Uint8Array(1024 * 1024 * 3);
  for (let y = 0; y < 1024; y++) {
    for (let x = 0; x < 1024; x++) {
      let r = 0;
      let g = 0;
      let b = 0;
      for (let dy = 0; dy < SS; dy++) {
        for (let dx = 0; dx < SS; dx++) {
          const i = ((y * SS + dy) * W + (x * SS + dx)) * 3;
          r += buf[i];
          g += buf[i + 1];
          b += buf[i + 2];
        }
      }
      const n = SS * SS;
      // Warm light from the top-left + gentle vignette.
      const dxn = (x - 300) / 1024;
      const dyn = (y - 220) / 1024;
      const light = 1 + 0.10 * Math.exp(-(dxn * dxn + dyn * dyn) * 3.2);
      const vx = (x - 512) / 512;
      const vy = (y - 512) / 512;
      const v = 1 - 0.20 * Math.pow(clamp((vx * vx + vy * vy - 0.55) / 0.9, 0, 1), 1.4);
      const o = (y * 1024 + x) * 3;
      out[o] = clamp(((r / n) * light + 6) * v, 0, 255);
      out[o + 1] = clamp(((g / n) * light + 2) * v, 0, 255);
      out[o + 2] = clamp((b / n) * light * v, 0, 255);
    }
  }

  const png = encodePNG(out, 1024, 1024);
  const target = process.env.ENTRY_PNG ?? "/output/entry.png";
  mkdirSync(target.slice(0, target.lastIndexOf("/")), { recursive: true });
  writeFileSync(target, png);
  const sha = createHash("sha256").update(png).digest("hex");
  console.log(
    JSON.stringify({ file: target, bytes: png.length, sha256: sha, size: "1024x1024" }),
  );
  if (png.length > 1048576) {
    console.error("OVER GATE: entry.png exceeds 1 MiB");
    process.exit(1);
  }
}

main();
