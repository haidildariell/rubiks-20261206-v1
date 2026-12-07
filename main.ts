// rubiks-20261206-v1: a two-phase (Kociemba) Rubik's Cube solver for make.fun's
// rubiks-cube-solver-01-run-20261206. One run answers every instance in the input
// directory: cube.txt holds a 54-letter facelet string (faces U, R, F, D, L, B,
// Kociemba's order); solution.txt receives a move string in the half-turn metric.
// The search is an anytime two-phase IDA*: phase 1 brings the cube into the
// subgroup <U, D, R2, L2, F2, B2>, phase 2 finishes it there, and the solver keeps
// the shortest complete solution it finds. All budgets are counted in search
// nodes, never in wall-clock time, so two executions write identical bytes.
// Tables are built in RAM at startup; the repository stays small.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Cubie model. Corners: URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB. Edges: UR, UF,
// UL, UB, DR, DF, DL, DB, FR, FL, BL, BR. A move number is face * 3 + power,
// power 0 a clockwise quarter turn, 1 a half turn, 2 a counter-clockwise one.
// ---------------------------------------------------------------------------
const FACES = 'URFDLB';

// The six clockwise face turns as cubie permutations and orientation deltas.
const BCP: number[][] = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BCO: number[][] = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BEP: number[][] = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BEO: number[][] = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// The 18 moves, expanded once: MCP[m][to] is the corner position the corner now
// at `to` came from, and likewise for the other three arrays.
const MCP: number[][] = [];
const MCO: number[][] = [];
const MEP: number[][] = [];
const MEO: number[][] = [];
for (let face = 0; face < 6; face++) {
  let cp = [0, 1, 2, 3, 4, 5, 6, 7];
  let co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  let eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let power = 0; power < 3; power++) {
    const ncp = new Array<number>(8);
    const nco = new Array<number>(8);
    const nep = new Array<number>(12);
    const neo = new Array<number>(12);
    for (let to = 0; to < 8; to++) {
      ncp[to] = cp[BCP[face][to]];
      nco[to] = (co[BCP[face][to]] + BCO[face][to]) % 3;
    }
    for (let to = 0; to < 12; to++) {
      nep[to] = ep[BEP[face][to]];
      neo[to] = (eo[BEP[face][to]] + BEO[face][to]) % 2;
    }
    cp = ncp; co = nco; ep = nep; eo = neo;
    MCP.push(cp); MCO.push(co); MEP.push(ep); MEO.push(eo);
  }
}

interface Cubie { cp: number[]; co: number[]; ep: number[]; eo: number[] }

function identityCubie(): Cubie {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

/** Returns `a` followed by move `m` (a new cubie; `a` is untouched). */
function applyMove(a: Cubie, m: number): Cubie {
  const cp = new Array<number>(8);
  const co = new Array<number>(8);
  const ep = new Array<number>(12);
  const eo = new Array<number>(12);
  const p = MCP[m], o = MCO[m], q = MEP[m], r = MEO[m];
  for (let to = 0; to < 8; to++) { cp[to] = a.cp[p[to]]; co[to] = (a.co[p[to]] + o[to]) % 3; }
  for (let to = 0; to < 12; to++) { ep[to] = a.ep[q[to]]; eo[to] = (a.eo[q[to]] + r[to]) % 2; }
  return { cp, co, ep, eo };
}

function isSolvedCube(c: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Facelet layout of the net (Kociemba's order): corner and edge facelet indices.
const CORNER_FACELET: number[][] = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET: number[][] = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

/** The cubie a facelet string names, or null when it names none. */
function fromFacelets(s: string): Cubie | null {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  const c = identityCubie();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const want = s[CORNER_FACELET[i][ori]] + s[CORNER_FACELET[i][(ori + 1) % 3]] + s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.indexOf(want);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.indexOf(a + b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.indexOf(b + a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

// ---------------------------------------------------------------------------
// Coordinates. Phase 1: twist (3^7), flip (2^11) and the slice combination
// (which four edge positions hold the FR, FL, BL, BR edges). Phase 2: the
// corner permutation (8!), the UD-edge permutation (8!) and the slice-edge
// permutation (4!).
// ---------------------------------------------------------------------------
const CNK: number[][] = [];
for (let n = 0; n <= 12; n++) {
  CNK.push([]);
  for (let k = 0; k <= 4; k++) {
    CNK[n].push(k === 0 ? 1 : n === 0 ? 0 : CNK[n - 1][k] + CNK[n - 1][k - 1]);
  }
}

function twistCoord(co: number[]): number {
  let t = 0;
  for (let i = 0; i < 7; i++) t = t * 3 + co[i];
  return t;
}
function flipCoord(eo: number[]): number {
  let f = 0;
  for (let i = 0; i < 11; i++) f = f * 2 + eo[i];
  return f;
}
function sliceCoord(ep: number[]): number {
  let coord = 0, k = 0;
  for (let p = 0; p < 12; p++) if (ep[p] >= 8) { k++; coord += CNK[p][k]; }
  return coord;
}
const SLICE_GOAL = 494; // the combination {8, 9, 10, 11}

/** Rank of a permutation of 0..n-1 (Lehmer code). */
function permRank(a: number[], n: number): number {
  let rank = 0, used = 0;
  for (let i = 0; i < n; i++) {
    const v = a[i];
    let smaller = v;
    let bits = used & ((1 << v) - 1);
    while (bits) { smaller -= bits & 1; bits >>= 1; }
    rank = rank * (n - i) + smaller;
    used |= 1 << v;
  }
  return rank;
}
/** The permutation of 0..n-1 with the given rank, written into `out`. */
function permUnrank(rank: number, n: number, out: number[]): void {
  const digits = new Array<number>(n);
  for (let i = n - 1; i >= 0; i--) { digits[i] = rank % (n - i); rank = (rank / (n - i)) | 0; }
  let used = 0;
  for (let i = 0; i < n; i++) {
    let d = digits[i];
    let v = 0;
    while (true) {
      if (!(used & (1 << v))) { if (d === 0) break; d--; }
      v++;
    }
    out[i] = v;
    used |= 1 << v;
  }
}

// ---------------------------------------------------------------------------
// Move tables on coordinates, then breadth-first pruning tables over pairs of
// coordinates. Everything is computed at startup from the cubie model above.
// ---------------------------------------------------------------------------
const twistMove = new Uint16Array(2187 * 18);
const flipMove = new Uint16Array(2048 * 18);
const sliceMove = new Uint16Array(495 * 18);
// The ten moves that keep the phase-1 subgroup: U, U2, U', D, D2, D', R2, L2, F2, B2.
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const cornerMove = new Uint16Array(40320 * 10);
const edgeMove = new Uint16Array(40320 * 10);
const slicePermMove = new Uint8Array(24 * 10);

function buildMoveTables(): void {
  const co = new Array<number>(8);
  const eo = new Array<number>(12);
  for (let t = 0; t < 2187; t++) {
    let x = t, sum = 0;
    for (let i = 6; i >= 0; i--) { co[i] = x % 3; x = (x / 3) | 0; sum += co[i]; }
    co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const p = MCP[m], o = MCO[m];
      let nt = 0;
      for (let to = 0; to < 7; to++) nt = nt * 3 + ((co[p[to]] + o[to]) % 3);
      twistMove[t * 18 + m] = nt;
    }
  }
  for (let f = 0; f < 2048; f++) {
    let sum = 0;
    for (let i = 0; i < 11; i++) { eo[i] = (f >> (10 - i)) & 1; sum += eo[i]; }
    eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) {
      const q = MEP[m], r = MEO[m];
      let nf = 0;
      for (let to = 0; to < 11; to++) nf = nf * 2 + ((eo[q[to]] + r[to]) % 2);
      flipMove[f * 18 + m] = nf;
    }
  }
  // Slice combination: work on the set of positions holding a slice edge.
  const isSlice = new Array<boolean>(12);
  const after = new Array<boolean>(12);
  for (let s = 0; s < 495; s++) {
    // Unrank the combination: positions p1 < p2 < p3 < p4 of the slice edges.
    let rest = s;
    const pos = new Array<number>(4);
    for (let k = 4; k >= 1; k--) {
      let p = k - 1;
      while (CNK[p + 1][k] <= rest) p++;
      pos[k - 1] = p;
      rest -= CNK[p][k];
    }
    for (let i = 0; i < 12; i++) isSlice[i] = false;
    for (const p of pos) isSlice[p] = true;
    for (let m = 0; m < 18; m++) {
      const q = MEP[m];
      for (let to = 0; to < 12; to++) after[to] = isSlice[q[to]];
      let coord = 0, k = 0;
      for (let p = 0; p < 12; p++) if (after[p]) { k++; coord += CNK[p][k]; }
      sliceMove[s * 18 + m] = coord;
    }
  }
  // Phase-2 permutation coordinates: unrank each permutation once, then apply.
  const perm = new Array<number>(8);
  const np = new Array<number>(8);
  for (let r = 0; r < 40320; r++) {
    permUnrank(r, 8, perm);
    for (let j = 0; j < 10; j++) {
      const m = P2MOVES[j];
      const p = MCP[m];
      for (let to = 0; to < 8; to++) np[to] = perm[p[to]];
      cornerMove[r * 10 + j] = permRank(np, 8);
      const q = MEP[m];
      for (let to = 0; to < 8; to++) np[to] = perm[q[to]];
      edgeMove[r * 10 + j] = permRank(np, 8);
    }
  }
  const perm4 = new Array<number>(4);
  const full = new Array<number>(12);
  const nf = new Array<number>(12);
  for (let r = 0; r < 24; r++) {
    permUnrank(r, 4, perm4);
    for (let i = 0; i < 8; i++) full[i] = i;
    for (let i = 0; i < 4; i++) full[8 + i] = 8 + perm4[i];
    for (let j = 0; j < 10; j++) {
      const q = MEP[P2MOVES[j]];
      for (let to = 0; to < 12; to++) nf[to] = full[q[to]];
      for (let i = 0; i < 4; i++) perm4[i] = nf[8 + i] - 8;
      slicePermMove[r * 10 + j] = permRank(perm4, 4);
    }
  }
}

/** BFS distances from (startA, startB) over paired coordinates. */
function buildPrune(nA: number, nB: number, mvA: Uint16Array | Uint8Array, mvB: Uint16Array | Uint8Array, nMoves: number, startA: number, startB: number): Uint8Array {
  const dist = new Uint8Array(nA * nB).fill(255);
  const queue = new Int32Array(nA * nB);
  let qh = 0, qt = 0;
  const s = startA * nB + startB;
  dist[s] = 0;
  queue[qt++] = s;
  while (qh < qt) {
    const cur = queue[qh++];
    const a = (cur / nB) | 0;
    const b = cur - a * nB;
    const d = dist[cur] + 1;
    const aBase = a * nMoves, bBase = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ni = mvA[aBase + m] * nB + mvB[bBase + m];
      if (dist[ni] === 255) { dist[ni] = d; queue[qt++] = ni; }
    }
  }
  return dist;
}

let pruneTS: Uint8Array; // (twist, slice)
let pruneFS: Uint8Array; // (flip, slice)
let pruneCS: Uint8Array; // (cornerPerm, slicePerm)
let pruneES: Uint8Array; // (edgePerm, slicePerm)

function initTables(): void {
  buildMoveTables();
  pruneTS = buildPrune(2187, 495, twistMove, sliceMove, 18, 0, SLICE_GOAL);
  pruneFS = buildPrune(2048, 495, flipMove, sliceMove, 18, 0, SLICE_GOAL);
  pruneCS = buildPrune(40320, 24, cornerMove, slicePermMove, 10, 0, 0);
  pruneES = buildPrune(40320, 24, edgeMove, slicePermMove, 10, 0, 0);
}

// ---------------------------------------------------------------------------
// Search. Phase 1 is an IDA* enumeration over (twist, flip, slice); every
// phase-1 solution is completed by an optimal phase-2 IDA* over (cornerPerm,
// edgePerm, slicePerm), and the shortest merged result is kept. Consecutive
// moves on the same face are skipped, and opposite faces are only ever played
// in the order U before D, R before L, F before B (opposite turns commute, so
// every reachable state keeps a canonical sequence of the same length).
// ---------------------------------------------------------------------------
const p1stack = new Int32Array(40);
const p2stack = new Int32Array(40);
// Phase-1 move-ordering scratch, one row per remaining depth, shared by
// every search so nodes allocate nothing.
const o1m = new Int32Array(15 * 18);
const o1h = new Int32Array(15 * 18);
let p1len = 0;
let p2len = 0;
let nodes = 0;
let budget = 0;
let aborted = false;
let levelDone = false;
let stopAtFirst = false;
let curT = 99; // the total length the current sweep aims at
// Optimal phase-2 completions per phase-1 end state, reused across sweeps.
const p2cache = new Map<number, number[]>();
let startCubie: Cubie = identityCubie();
let bestMoves: number[] = [];
let bestLen = 99;

function mergeMoves(a: Int32Array, na: number, b: Int32Array, nb: number): number[] {
  const out: number[] = [];
  for (let i = 0; i < na; i++) out.push(a[i]);
  let start = 0;
  if (na > 0 && nb > 0) {
    const last = a[na - 1], first = b[0];
    if (((last / 3) | 0) === ((first / 3) | 0)) {
      const turns = ((last % 3) + 1 + (first % 3) + 1) % 4;
      out.pop();
      start = 1;
      if (turns !== 0) out.push(((last / 3) | 0) * 3 + (turns - 1));
    }
  }
  for (let i = start; i < nb; i++) out.push(b[i]);
  return out;
}

/** Admissible phase-1 distance estimate: the max of the two table lookups. */
function hPhase1(tw: number, fl: number, sl: number): number {
  const a = pruneTS[tw * 495 + sl];
  const b = pruneFS[fl * 495 + sl];
  return a > b ? a : b;
}
/** Admissible phase-2 distance estimate, likewise. */
function hPhase2(cp: number, ep: number, sp: number): number {
  const a = pruneCS[cp * 24 + sp];
  const b = pruneES[ep * 24 + sp];
  return a > b ? a : b;
}

function dfs2(cp: number, ep: number, sp: number, depth: number, lastFace: number): boolean {
  if (aborted || levelDone) return false;
  if (++nodes > budget) { aborted = true; return false; }
  const h = hPhase2(cp, ep, sp);
  if (h > depth) return false;
  if (h === 0) return true;
  if (depth === 0) return false;
  for (let j = 0; j < 10; j++) {
    const m = P2MOVES[j];
    const f = (m / 3) | 0;
    if (f === lastFace || f + 3 === lastFace) continue;
    p2stack[p2len++] = m;
    if (dfs2(cornerMove[cp * 10 + j], edgeMove[ep * 10 + j], slicePermMove[sp * 10 + j], depth - 1, f)) return true;
    p2len--;
    if (aborted || levelDone) return false;
  }
  return false;
}

/** Completes the phase-1 sequence on p1stack with an optimal phase 2. */
function completePhase2(): void {
  let c = startCubie;
  for (let i = 0; i < p1len; i++) c = applyMove(c, p1stack[i]);
  const cpR = permRank(c.cp, 8);
  const epR = permRank(c.ep, 8);
  const spArr = [c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8];
  const spR = permRank(spArr, 4);
  const h2 = hPhase2(cpR, epR, spR);
  const goal = bestLen < curT ? bestLen : curT;
  let limit = goal - p1len + 1; // a boundary merge can save a move or two
  if (limit > 20) limit = 20;
  if (limit < h2) return;
  const key = (cpR * 40320 + epR) * 24 + spR;
  const cached = p2cache.get(key);
  if (cached !== undefined) {
    if (cached.length <= limit) {
      const tmp = new Int32Array(cached.length);
      for (let i = 0; i < cached.length; i++) tmp[i] = cached[i];
      const merged = mergeMoves(p1stack, p1len, tmp, tmp.length);
      if (merged.length < bestLen) { bestLen = merged.length; bestMoves = merged; }
    }
    return;
  }
  for (let d2 = h2; d2 <= limit; d2++) {
    p2len = 0;
    if (dfs2(cpR, epR, spR, d2, -1)) {
      const seq: number[] = [];
      for (let i = 0; i < p2len; i++) seq.push(p2stack[i]);
      if (p2cache.size < 400000) p2cache.set(key, seq);
      const merged = mergeMoves(p1stack, p1len, p2stack, p2len);
      if (merged.length < bestLen) { bestLen = merged.length; bestMoves = merged; }
      return;
    }
    if (aborted || levelDone) return;
  }
}

function dfs1(tw: number, fl: number, sl: number, depth: number, lastFace: number): void {
  if (aborted || levelDone) return;
  if (++nodes > budget) { aborted = true; return; }
  const h = hPhase1(tw, fl, sl);
  if (h > depth) return;
  if (h === 0) {
    completePhase2();
    if (stopAtFirst && bestLen < 99) aborted = true;
    if (!stopAtFirst && bestLen <= curT) levelDone = true;
    return;
  }
  if (depth === 0) return;
  // Try moves in ascending (twist, slice) distance first: that one table is
  // cheap to consult per child, and steering the enumeration toward the goal
  // finds short completions early, which tightens every later bound. The
  // scratch rows are indexed by remaining depth, so nodes allocate nothing.
  const base = depth * 18;
  let cnt = 0;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace || f + 3 === lastFace) continue;
    const key = pruneTS[twistMove[tw * 18 + m] * 495 + sliceMove[sl * 18 + m]];
    if (key > depth - 1) continue; // the full heuristic is never smaller
    let k = cnt;
    while (k > 0 && o1h[base + k - 1] > key) { o1m[base + k] = o1m[base + k - 1]; o1h[base + k] = o1h[base + k - 1]; k--; }
    o1m[base + k] = m; o1h[base + k] = key;
    cnt++;
  }
  for (let i = 0; i < cnt; i++) {
    const m = o1m[base + i];
    p1stack[p1len++] = m;
    dfs1(twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m], depth - 1, (m / 3) | 0);
    p1len--;
    if (aborted || levelDone) return;
  }
}

const FIRST_NODES = 3000000;    // guarantees a first solution per cube
const ANYTIME_NODES = 12000000; // improvement search per cube

function solveCube(start: Cubie): number[] {
  startCubie = start;
  bestMoves = [];
  bestLen = 99;
  p2cache.clear();
  const tw0 = twistCoord(start.co);
  const fl0 = flipCoord(start.eo);
  const sl0 = sliceCoord(start.ep);
  const h1 = hPhase1(tw0, fl0, sl0);
  // Pass 1: a first complete solution, as fast as the tables allow.
  stopAtFirst = true;
  curT = 99; levelDone = false;
  nodes = 0; aborted = false; budget = FIRST_NODES;
  for (let d1 = h1; d1 <= 13 && bestLen === 99 && !aborted; d1++) {
    p1len = 0;
    dfs1(tw0, fl0, sl0, d1, -1);
  }
  // Pass 2: sweeps by total length. A sweep at target T enumerates phase 1
  // once (early acceptance covers every shorter phase-1 length) and completes
  // each state with the optimal phase 2 the target allows; cached completions
  // make later sweeps cheap. A sweep that finds nothing at T = bestLen - 1
  // proves the standing solution is the two-phase optimum, so we stop there.
  if (bestLen > 15) {
    stopAtFirst = false;
    nodes = 0; aborted = false; budget = ANYTIME_NODES;
    let T = bestLen - 1;
    while (!aborted && T >= 15) {
      curT = T;
      levelDone = false;
      p1len = 0;
      dfs1(tw0, fl0, sl0, Math.min(13, T), -1);
      if (aborted || !levelDone) break;
      T = bestLen - 1;
    }
    curT = 99;
    levelDone = false;
  }
  // Verify by replay; on any surprise, fall back to a deeper first-solution pass.
  let check = start;
  for (const m of bestMoves) check = applyMove(check, m);
  if (!isSolvedCube(check)) {
    stopAtFirst = true;
    bestLen = 99; bestMoves = [];
    nodes = 0; aborted = false; budget = FIRST_NODES * 8;
    for (let d1 = h1; d1 <= 14 && bestLen === 99 && !aborted; d1++) {
      p1len = 0;
      dfs1(tw0, fl0, sl0, d1, -1);
    }
  }
  return bestMoves;
}

// ---------------------------------------------------------------------------
// Driver: build the tables once, then answer every instance in the input dir.
// ---------------------------------------------------------------------------
const moveName = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
for (const id of readdirSync(I).sort()) {
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  const moves = cube === null ? [] : solveCube(cube);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
