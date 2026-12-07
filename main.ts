// Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver" bounty.
// A Kociemba-style two-phase solver whose pruning tables are merged coordinates
// (orientation x slice, permutation x slice) built by BFS at startup. Phase 1 is
// re-solved at increasing depths and each phase-1 solution is completed optimally
// in phase 2, keeping the shortest total. All budgets are counted in search nodes,
// never in wall-clock time, so two runs on the same input give the same answers.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------- cubie model (the competition's cube definition) ----------
// Corners URF UFL ULB UBR DFR DLF DBL DRB = 0..7; edges UR UF UL UB DR DF DL DB FR FL BL BR = 0..11.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
const FACE_NAME = 'URFDLB';

// 18 moves: move = face * 3 + power (0 = quarter, 1 = half, 2 = counter-quarter).
const MCP: number[][] = [], MCO: number[][] = [], MEP: number[][] = [], MEO: number[][] = [];
{
  const idC = [0, 1, 2, 3, 4, 5, 6, 7], idE = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  const z8 = [0, 0, 0, 0, 0, 0, 0, 0], z12 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  const compose = (aCp: number[], aCo: number[], aEp: number[], aEo: number[], b: any) => {
    const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
    for (let i = 0; i < 8; i++) { cp[i] = aCp[b.cp[i]]; co[i] = (aCo[b.cp[i]] + b.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { ep[i] = aEp[b.ep[i]]; eo[i] = (aEo[b.ep[i]] + b.eo[i]) % 2; }
    return [cp, co, ep, eo];
  };
  for (let face = 0; face < 6; face++) {
    let cur: any = [idC, z8, idE, z12];
    for (let power = 0; power < 3; power++) {
      cur = compose(cur[0], cur[1], cur[2], cur[3], BASIC[face]);
      MCP.push(cur[0]); MCO.push(cur[1]); MEP.push(cur[2]); MEO.push(cur[3]);
    }
  }
}

// ---------- facelet string -> cubie state ----------
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s: string) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const letters = CORNER_FACELET[i].map((p) => s[p]);
    let cubie = -1;
    for (let c = 0; c < 8; c++) {
      const cc = CORNER_COLOR[c];
      if (letters.includes(cc[0]) && letters.includes(cc[1]) && letters.includes(cc[2])) { cubie = c; break; }
    }
    cp[i] = cubie;
    co[i] = letters.indexOf(CORNER_COLOR[cubie][0]);
  }
  for (let i = 0; i < 12; i++) {
    const letters = EDGE_FACELET[i].map((p) => s[p]);
    let cubie = -1;
    for (let e = 0; e < 12; e++) {
      const ec = EDGE_COLOR[e];
      if (letters.includes(ec[0]) && letters.includes(ec[1])) { cubie = e; break; }
    }
    ep[i] = cubie;
    eo[i] = letters[0] === EDGE_COLOR[cubie][0] ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

type State = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const INV_POWER = [2, 1, 0];
function applyInPlace(s: State, m: number) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = s.cp[MCP[m][i]]; co[i] = (s.co[MCP[m][i]] + MCO[m][i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = s.ep[MEP[m][i]]; eo[i] = s.eo[MEP[m][i]] ^ MEO[m][i]; }
  s.cp = cp; s.co = co; s.ep = ep; s.eo = eo;
}
const cloneState = (s: State): State => ({ cp: s.cp.slice(), co: s.co.slice(), ep: s.ep.slice(), eo: s.eo.slice() });

// ---------- coordinates ----------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function rankPerm(p: number[]): number {
  let rank = 0;
  for (let i = 0; i < p.length; i++) {
    let smaller = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) smaller++;
    rank += smaller * FACT[p.length - 1 - i];
  }
  return rank;
}
function unrankPerm(rank: number, n: number): number[] {
  const avail = [...Array(n).keys()];
  const out = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const idx = Math.floor(rank / f);
    rank -= idx * f;
    out[i] = avail.splice(idx, 1)[0];
  }
  return out;
}
const BINOM: number[][] = [];
for (let n = 0; n <= 12; n++) { BINOM.push([]); for (let k = 0; k <= 12; k++) BINOM[n][k] = k > n ? 0 : k === 0 || k === n ? 1 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]; }
function combRank(mask: number): number {
  const pos: number[] = [];
  for (let i = 0; i < 12; i++) if (mask & (1 << i)) pos.push(i);
  let rank = 0;
  for (let j = 0; j < pos.length; j++) rank += BINOM[pos[j]][j + 1];
  return rank;
}
function combUnrank(rank: number): number {
  let mask = 0, left = 4;
  for (let i = 11; i >= 0 && left > 0; i--) {
    if (BINOM[i][left] <= rank) { rank -= BINOM[i][left]; mask |= 1 << i; left--; }
  }
  return mask;
}
const SLICE_HOME = combRank(0b111100000000);

const coCodeOf = (co: number[]) => { let x = 0; for (let i = 0; i < 7; i++) x = x * 3 + co[i]; return x; };
const eoCodeOf = (eo: number[]) => { let x = 0; for (let i = 0; i < 11; i++) x = x * 2 + eo[i]; return x; };
const sliceCodeOf = (ep: number[]) => { let mask = 0; for (let i = 0; i < 12; i++) if (ep[i] >= 8) mask |= 1 << i; return combRank(mask); };
const cpRankOf = (cp: number[]) => rankPerm(cp);
const udRankOf = (ep: number[]) => rankPerm(ep.slice(0, 8));
const spCodeOf = (ep: number[]) => rankPerm([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]);

// ---------- coordinate move tables ----------
const G1_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U,U2,U',D,D2,D',R2,F2,L2,B2
const coMove = new Uint16Array(2187 * 18);
const eoMove = new Uint16Array(2048 * 18);
const sliceMove = new Uint16Array(495 * 18);
{
  const co = new Array(8), nc = new Array(8);
  for (let code = 0; code < 2187; code++) {
    let x = code, sum = 0;
    for (let i = 6; i >= 0; i--) { co[i] = x % 3; x = (x / 3) | 0; sum += co[i]; }
    co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      for (let i = 0; i < 8; i++) nc[i] = (co[MCP[m][i]] + MCO[m][i]) % 3;
      coMove[code * 18 + m] = coCodeOf(nc);
    }
  }
  const eo = new Array(12), ne = new Array(12);
  for (let code = 0; code < 2048; code++) {
    let x = code, sum = 0;
    for (let i = 10; i >= 0; i--) { eo[i] = x % 2; x = (x / 2) | 0; sum += eo[i]; }
    eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) {
      for (let i = 0; i < 12; i++) ne[i] = eo[MEP[m][i]] ^ MEO[m][i];
      eoMove[code * 18 + m] = eoCodeOf(ne);
    }
  }
  for (let code = 0; code < 495; code++) {
    const mask = combUnrank(code);
    for (let m = 0; m < 18; m++) {
      let nm = 0;
      for (let i = 0; i < 12; i++) if (mask & (1 << MEP[m][i])) nm |= 1 << i;
      sliceMove[code * 18 + m] = combRank(nm);
    }
  }
}
const cpMoveG1 = new Uint16Array(40320 * 10);
const udMoveG1 = new Uint16Array(40320 * 10);
const spMoveG1 = new Uint8Array(24 * 10);
{
  for (let rank = 0; rank < 40320; rank++) {
    const perm = unrankPerm(rank, 8);
    for (let g = 0; g < 10; g++) {
      const m = G1_MOVES[g];
      const np = new Array(8);
      for (let i = 0; i < 8; i++) np[i] = perm[MCP[m][i]];
      cpMoveG1[rank * 10 + g] = rankPerm(np);
      // UD edges: representative ep with this perm in positions 0..7
      const ep = perm.concat([8, 9, 10, 11]);
      const ne = new Array(12);
      for (let i = 0; i < 12; i++) ne[i] = ep[MEP[m][i]];
      udMoveG1[rank * 10 + g] = rankPerm(ne.slice(0, 8));
    }
  }
  for (let rank = 0; rank < 24; rank++) {
    const perm = unrankPerm(rank, 4);
    const ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(perm.map((v) => v + 8));
    for (let g = 0; g < 10; g++) {
      const m = G1_MOVES[g];
      const ne = new Array(12);
      for (let i = 0; i < 12; i++) ne[i] = ep[MEP[m][i]];
      spMoveG1[rank * 10 + g] = rankPerm([ne[8] - 8, ne[9] - 8, ne[10] - 8, ne[11] - 8]);
    }
  }
}

// ---------- merged pruning tables (BFS from the goal pair) ----------
function bfsMerged(size: number, start: number, neighbors: (idx: number, out: number[]) => void, width: number): Uint8Array {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  dist[start] = 0; queue[tail++] = start;
  const out = new Array(width);
  while (head < tail) {
    const idx = queue[head++];
    const d = dist[idx] + 1;
    neighbors(idx, out);
    for (let i = 0; i < width; i++) {
      const n = out[i];
      if (dist[n] === 255) { dist[n] = d; queue[tail++] = n; }
    }
  }
  return dist;
}
const distCoSlice = bfsMerged(2187 * 495, SLICE_HOME, (idx, out) => {
  const co = (idx / 495) | 0, sl = idx % 495;
  for (let m = 0; m < 18; m++) out[m] = coMove[co * 18 + m] * 495 + sliceMove[sl * 18 + m];
}, 18);
const distEoSlice = bfsMerged(2048 * 495, SLICE_HOME, (idx, out) => {
  const eo = (idx / 495) | 0, sl = idx % 495;
  for (let m = 0; m < 18; m++) out[m] = eoMove[eo * 18 + m] * 495 + sliceMove[sl * 18 + m];
}, 18);
const distCpSlice = bfsMerged(40320 * 24, 0, (idx, out) => {
  const cp = (idx / 24) | 0, sp = idx % 24;
  for (let g = 0; g < 10; g++) out[g] = cpMoveG1[cp * 10 + g] * 24 + spMoveG1[sp * 10 + g];
}, 10);
const distUdSlice = bfsMerged(40320 * 24, 0, (idx, out) => {
  const ud = (idx / 24) | 0, sp = idx % 24;
  for (let g = 0; g < 10; g++) out[g] = udMoveG1[ud * 10 + g] * 24 + spMoveG1[sp * 10 + g];
}, 10);

const hPhase1 = (s: State) => {
  const sl = sliceCodeOf(s.ep);
  return Math.max(distCoSlice[coCodeOf(s.co) * 495 + sl], distEoSlice[eoCodeOf(s.eo) * 495 + sl]);
};
const hPhase2 = (s: State) => {
  const sp = spCodeOf(s.ep);
  return Math.max(distCpSlice[cpRankOf(s.cp) * 24 + sp], distUdSlice[udRankOf(s.ep) * 24 + sp]);
};

// ---------- search ----------
let nodes = 0, nodeCap = 0, aborted = false;

function dfsPhase2(s: State, depth: number, prevFace: number, path: number[]): boolean {
  if (nodes++ > nodeCap) { aborted = true; return false; }
  const h = hPhase2(s);
  if (h > depth) return false;
  if (h === 0) return true;
  if (depth === 0) return false;
  for (const m of G1_MOVES) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && face === (prevFace + 3) % 6 && face < prevFace) continue;
    applyInPlace(s, m);
    path.push(m);
    if (dfsPhase2(s, depth - 1, face, path)) return true;
    path.pop();
    applyInPlace(s, face * 3 + INV_POWER[m % 3]);
    if (aborted) return false;
  }
  return false;
}
function solvePhase2(start: State, maxDepth: number, budget: number): number[] | null {
  nodes = 0; nodeCap = budget; aborted = false;
  const s = cloneState(start);
  for (let d = hPhase2(s); d <= maxDepth; d++) {
    const path: number[] = [];
    if (dfsPhase2(s, d, -1, path)) return path;
    if (aborted) return null;
  }
  return null;
}

function dfsPhase1(s: State, depth: number, prevFace: number, path: number[], out: { state: State; path: number[] }[], limit: number) {
  if (out.length >= limit || aborted) return;
  if (nodes++ > nodeCap) { aborted = true; return; }
  const h = hPhase1(s);
  if (h > depth) return;
  if (depth === 0) {
    if (h === 0) out.push({ state: cloneState(s), path: path.slice() });
    return;
  }
  for (let face = 0; face < 6; face++) {
    if (face === prevFace) continue;
    if (prevFace >= 0 && face === (prevFace + 3) % 6 && face < prevFace) continue;
    for (let power = 0; power < 3; power++) {
      const m = face * 3 + power;
      applyInPlace(s, m);
      path.push(m);
      dfsPhase1(s, depth - 1, face, path, out, limit);
      path.pop();
      applyInPlace(s, face * 3 + INV_POWER[power]);
      if (out.length >= limit || aborted) return;
    }
  }
}

function inverseState(s: State): State {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[s.cp[i]] = i; co[s.cp[i]] = (3 - s.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[s.ep[i]] = i; eo[s.ep[i]] = s.eo[i]; }
  return { cp, co, ep, eo };
}

function solveCube(start: State): number[] {
  const direct = solveTwoPhase(start);
  const inv = solveTwoPhase(inverseState(start));
  let viaInverse: number[] | null = null;
  if (inv) viaInverse = inv.slice().reverse().map((m) => ((m / 3) | 0) * 3 + INV_POWER[m % 3]);
  if (direct && viaInverse) return viaInverse.length < direct.length ? viaInverse : direct;
  return (direct ?? viaInverse) ?? [];
}

function solveTwoPhase(start: State): number[] | null {
  let best: number[] | null = null;
  const d1min = hPhase1(start);
  for (let d1 = d1min; d1 <= d1min + 5; d1++) {
    if (best && d1 >= best.length) break;
    nodes = 0; nodeCap = 600000; aborted = false;
    const sols: { state: State; path: number[] }[] = [];
    dfsPhase1(cloneState(start), d1, -1, [], sols, 120);
    sols.sort((a, b) => hPhase2(a.state) - hPhase2(b.state));
    for (const sol of sols.slice(0, 32)) {
      const cap = best ? best.length - d1 - 1 : 22;
      if (cap < hPhase2(sol.state)) continue;
      const p2 = solvePhase2(sol.state, cap, 120000);
      if (p2) {
        const total = sol.path.concat(p2);
        if (!best || total.length < best.length) best = total;
      }
    }
  }
  return best;
}

// ---------- main ----------
const moveName = (m: number) => FACE_NAME[(m / 3) | 0] + (m % 3 === 1 ? '2' : m % 3 === 2 ? "'" : '');
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const solution = solveCube(fromFacelets(facelets));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), solution.map(moveName).join(' ') + '\n');
}
