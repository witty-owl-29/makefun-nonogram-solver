// Nonogram solver: portfolio of (1) exact line-DP propagation + probing + DFS for
// small/mid puzzles and (2) a CDCL SAT solver over an order-encoded automaton
// encoding of the line constraints for the 60-70 tier. All budgets are counted in
// work units (line solves / propagations / conflicts), never wall-clock time, so
// repeated runs are byte-identical. Cells: 0 unknown, 1 filled, 2 empty.
import { readFileSync, readdirSync, mkdirSync, writeFileSync, existsSync } from 'node:fs';
import { join } from 'node:path';

// Round-5 experiment knobs (env-driven for A/B; final values get hardcoded).
const K = (name, dflt) => dflt;

const U = 0, F = 1, E = 2;
const COUNT_CAP = 1000000;
const CLA_INV = 1 / 0.999;

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const parse = (s) => {
    const a = s.trim().split(' ').map(Number);
    return a.length === 1 && a[0] === 0 ? [] : a;
  };
  const rows = [], cols = [];
  for (let y = 0; y < H; y++) rows.push(parse(lines[1 + y]));
  for (let x = 0; x < W; x++) cols.push(parse(lines[1 + H + x]));
  return { W, H, rows, cols };
}

function gridText(P, grid) {
  const out = [];
  for (let y = 0; y < P.H; y++) {
    let s = '';
    for (let x = 0; x < P.W; x++) s += grid[y * P.W + x] === F ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

function lineClueOf(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === F) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function verifyGrid(P, grid) {
  const eq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < P.H; y++) if (!eq(lineClueOf(grid.subarray(y * P.W, (y + 1) * P.W)), P.rows[y])) return false;
  const col = new Int8Array(P.H);
  for (let x = 0; x < P.W; x++) {
    for (let y = 0; y < P.H; y++) col[y] = grid[y * P.W + x];
    if (!eq(lineClueOf(col), P.cols[x])) return false;
  }
  return true;
}

function unknownsOf(grid) { let n = 0; for (const c of grid) if (c === U) n++; return n; }

// ---------- exact line solver (forward/backward placement DP) ----------
// lineSolve(cells, clue, sc): cells Int8Array(L). Returns {ok, count, forced}
// where forced[t] in {U,F,E} is the value cell t takes in every consistent
// placement (U if placements disagree), count = capped #placements.
function lineSolve(cells, clue, sc) {
  const L = cells.length, k = clue.length;
  const W1 = L + 1;
  const pref = sc.pref, suff = sc.suff, cntF = sc.cntF, cntB = sc.cntB;
  // pref[j][i]: first j blocks placeable within cells[0..i-1]
  pref[0] = 1; cntF[0] = 1;
  for (let i = 1; i <= L; i++) { pref[i] = cells[i - 1] !== F && pref[i - 1] ? 1 : 0; cntF[i] = pref[i]; }
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 0; i <= L; i++) {
      let ok = 0, c = 0;
      if (i > 0 && cells[i - 1] !== F && pref[j * W1 + i - 1]) { ok = 1; c += cntF[j * W1 + i - 1]; }
      const s = i - len;
      if (s >= 0) {
        let fits = 1;
        for (let t = s; t < i; t++) if (cells[t] === E) { fits = 0; break; }
        if (fits) {
          if (j === 1) { if (pref[s]) { ok = 1; c += cntF[s]; } }
          else if (s >= 1 && cells[s - 1] !== F && pref[(j - 1) * W1 + s - 1]) { ok = 1; c += cntF[(j - 1) * W1 + s - 1]; }
        }
      }
      pref[j * W1 + i] = ok;
      cntF[j * W1 + i] = Math.min(c, COUNT_CAP);
    }
  }
  if (!pref[k * W1 + L]) return { ok: false, count: 0, forced: null };
  // suff[j][i]: blocks j..k-1 placeable within cells[i..L-1]
  suff[k * W1 + L] = 1; cntB[k * W1 + L] = 1;
  for (let i = L - 1; i >= 0; i--) { suff[k * W1 + i] = cells[i] !== F && suff[k * W1 + i + 1] ? 1 : 0; cntB[k * W1 + i] = suff[k * W1 + i]; }
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L; i >= 0; i--) {
      let ok = 0, c = 0;
      if (i < L && cells[i] !== F && suff[j * W1 + i + 1]) { ok = 1; c += cntB[j * W1 + i + 1]; }
      const e = i + len;
      if (e <= L) {
        let fits = 1;
        for (let t = i; t < e; t++) if (cells[t] === E) { fits = 0; break; }
        if (fits) {
          if (j === k - 1) { if (suff[(j + 1) * W1 + e]) { ok = 1; c += cntB[(j + 1) * W1 + e]; } }
          else if (e < L && cells[e] !== F && suff[(j + 1) * W1 + e + 1]) { ok = 1; c += cntB[(j + 1) * W1 + e + 1]; }
        }
      }
      suff[j * W1 + i] = ok;
      cntB[j * W1 + i] = Math.min(c, COUNT_CAP);
    }
  }
  const total = cntF[k * W1 + L];
  // forced via boolean reachability (counts are capped, so ratios are unsound)
  const forced = new Int8Array(L);
  for (let t = 0; t < L; t++) {
    if (cells[t] !== U) { forced[t] = cells[t]; continue; }
    let canCover = false;
    for (let j = 1; j <= k && !canCover; j++) {
      const len = clue[j - 1];
      for (let s = Math.max(0, t - len + 1); s <= t && s + len <= L; s++) {
        const e = s + len;
        let fits = 1;
        for (let u = s; u < e; u++) if (cells[u] === E) { fits = 0; break; }
        if (!fits) continue;
        const leftOk = j === 1 ? pref[s] : (s >= 1 && cells[s - 1] !== F && pref[(j - 1) * W1 + s - 1]);
        const rightOk = j === k ? suff[k * W1 + e] : (e < L && cells[e] !== F && suff[j * W1 + e + 1]);
        if (leftOk && rightOk) { canCover = true; break; }
      }
    }
    let canAvoid = false;
    for (let j = 0; j <= k; j++) {
      if (pref[j * W1 + t] && suff[j * W1 + t + 1]) { canAvoid = true; break; }
    }
    if (!canCover) forced[t] = E;
    else if (!canAvoid) forced[t] = F;
    else forced[t] = U;
  }
  return { ok: true, count: total, forced };
}

function makeScratch(maxL, maxK) {
  return {
    pref: new Uint8Array((maxK + 1) * (maxL + 1)),
    suff: new Uint8Array((maxK + 1) * (maxL + 1)),
    cntF: new Float64Array((maxK + 1) * (maxL + 1)),
    cntB: new Float64Array((maxK + 1) * (maxL + 1)),
    cover: new Float64Array(maxL),
  };
}

// ---------- propagation + probing + DFS engine ----------
function makeState(P) {
  const maxL = Math.max(P.W, P.H);
  const maxK = Math.max(1, ...P.rows.map((c) => c.length), ...P.cols.map((c) => c.length));
  const n = P.W * P.H;
  return {
    sc: makeScratch(maxL, maxK),
    work: 0, nodes: 0, out: false,
    rowCnt: new Float64Array(P.H).fill(COUNT_CAP),
    colCnt: new Float64Array(P.W).fill(COUNT_CAP),
    cache: new Map(),
    lineCells: new Int8Array(maxL),
    rowDirty: new Uint8Array(P.H),
    colDirty: new Uint8Array(P.W),
    candScore: new Float64Array(n),
    candIdx: [],
    trial: new Int8Array(n),
    resF: new Int8Array(n),
    resE: new Int8Array(n),
    dfsBufs: [],
  };
}

function solveLineCached(P, st, isRow, idx, grid) {
  const L = isRow ? P.W : P.H;
  const cells = st.lineCells;
  if (isRow) { for (let x = 0; x < L; x++) cells[x] = grid[idx * P.W + x]; }
  else { for (let y = 0; y < L; y++) cells[y] = grid[y * P.W + idx]; }
  const view = cells.subarray(0, L);
  // 53-bit FNV hash key (verified against stored cells on hit)
  let h1 = 2166136261 ^ (idx * 2 + (isRow ? 1 : 0)), h2 = 424673 ^ L;
  for (let i = 0; i < L; i++) {
    h1 = Math.imul(h1 ^ view[i], 16777619);
    h2 = Math.imul(h2 ^ (view[i] + 0x9e3779b9), 2246822519);
  }
  const key = (h1 >>> 0) * 4294967296 + (h2 >>> 0);
  st.work++;
  let ent = st.cache.get(key);
  if (ent) {
    let same = ent.view.length === L;
    if (same) for (let i = 0; i < L; i++) if (ent.view[i] !== view[i]) { same = false; break; }
    if (same) return ent.r;
    ent = null;
  }
  const r = lineSolve(view, isRow ? P.rows[idx] : P.cols[idx], st.sc);
  if (st.cache.size >= 8000) {
    let drop = 2000;
    for (const k of st.cache.keys()) { st.cache.delete(k); if (--drop <= 0) break; }
  }
  st.cache.set(key, { view: Int8Array.from(view), r });
  return r;
}

// propagate to fixpoint; returns false on contradiction. initRows/initCols: dirty seed lines (default all).
function propagate(P, st, grid, budget, initRows, initCols) {
  const rowDirty = st.rowDirty.fill(0);
  const colDirty = st.colDirty.fill(0);
  if (initRows) { for (const y of initRows) rowDirty[y] = 1; } else rowDirty.fill(1);
  if (initCols) { for (const x of initCols) colDirty[x] = 1; } else colDirty.fill(1);
  let anyRow = true, anyCol = true;
  while (anyRow || anyCol) {
    anyRow = false; anyCol = false;
    for (let y = 0; y < P.H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      const r = solveLineCached(P, st, true, y, grid);
      if (st.work > budget) { st.out = true; return false; }
      if (!r.ok) return false;
      st.rowCnt[y] = r.count;
      for (let x = 0; x < P.W; x++) {
        const f = r.forced[x];
        if (f !== U && grid[y * P.W + x] === U) {
          grid[y * P.W + x] = f;
          colDirty[x] = 1; anyCol = true;
        }
      }
    }
    for (let x = 0; x < P.W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      const r = solveLineCached(P, st, false, x, grid);
      if (st.work > budget) { st.out = true; return false; }
      if (!r.ok) return false;
      st.colCnt[x] = r.count;
      for (let y = 0; y < P.H; y++) {
        const f = r.forced[y];
        if (f !== U && grid[y * P.W + x] === U) {
          grid[y * P.W + x] = f;
          rowDirty[y] = 1; anyRow = true;
        }
      }
    }
  }
  return true;
}

// probing: trial both values per candidate cell; force on contradiction, merge agreements.
// Returns 'solved' | 'stuck' | 'contradiction'.
function probe(P, st, grid, budget, maxCandidates) {
  if (!propagate(P, st, grid, budget)) return st.out ? 'stuck' : 'contradiction';
  let progress = true;
  while (progress) {
    progress = false;
    if (unknownsOf(grid) === 0) return 'solved';
    if (st.work > budget) { st.out = true; return 'stuck'; }
    const idx = st.candIdx;
    idx.length = 0;
    for (let y = 0; y < P.H; y++) for (let x = 0; x < P.W; x++) {
      const i = y * P.W + x;
      if (grid[i] === U) { st.candScore[i] = Math.min(st.rowCnt[y], st.colCnt[x]); idx.push(i); }
    }
    idx.sort((a, b) => st.candScore[a] - st.candScore[b] || a - b);
    const trial = st.trial, resF = st.resF, resE = st.resE;
    const lim = Math.min(idx.length, maxCandidates);
    for (let ci = 0; ci < lim; ci++) {
      const i = idx[ci];
      if (grid[i] !== U) continue;
      if (st.work > budget) { st.out = true; return 'stuck'; }
      const cy = Math.floor(i / P.W), cx = i % P.W;
      trial.set(grid); trial[i] = F;
      const okF = propagate(P, st, trial, budget, [cy], [cx]);
      if (okF) resF.set(trial);
      trial.set(grid); trial[i] = E;
      const okE = propagate(P, st, trial, budget, [cy], [cx]);
      if (okE) resE.set(trial);
      if (!okF && !okE) return 'contradiction';
      if (!okF || !okE) {
        grid.set(okF ? resF : resE);
        progress = true;
        if (unknownsOf(grid) === 0) return 'solved';
        continue;
      }
      let merged = 0;
      for (let t = 0; t < grid.length; t++) {
        if (grid[t] === U && resF[t] !== U && resF[t] === resE[t]) { grid[t] = resF[t]; merged++; }
      }
      if (merged > 0) {
        progress = true;
        if (!propagate(P, st, grid, budget)) return st.out ? 'stuck' : 'contradiction';
        if (unknownsOf(grid) === 0) return 'solved';
      }
    }
  }
  return unknownsOf(grid) === 0 ? 'solved' : 'stuck';
}

function dfs(P, st, grid, budget, depth) {
  if (st.work > budget) { st.out = true; return null; }
  const pr = probe(P, st, grid, budget, depth <= 2 ? 200 : 60);
  if (pr === 'solved') return grid;
  if (pr === 'contradiction' || st.out) return null;
  st.nodes++;
  // strong branching: evaluate top candidates by bounded child probes (maximin)
  const idx = st.candIdx;
  idx.length = 0;
  for (let y = 0; y < P.H; y++) for (let x = 0; x < P.W; x++) {
    const i = y * P.W + x;
    if (grid[i] === U) { st.candScore[i] = Math.min(st.rowCnt[y], st.colCnt[x]); idx.push(i); }
  }
  idx.sort((a, b) => st.candScore[a] - st.candScore[b] || a - b);
  const base = unknownsOf(grid);
  const bufs = st.dfsBufs[depth] || (st.dfsBufs[depth] = {
    ev: [new Int8Array(grid.length), new Int8Array(grid.length)],
    best: [new Int8Array(grid.length), new Int8Array(grid.length)],
  });
  const top = idx.slice(0, depth <= 3 ? 10 : 4);
  let bestI = -1, bestScore = 0, bOk0 = false, bOk1 = false, bSol0 = false, bSol1 = false;
  for (const i of top) {
    let score = Infinity;
    const child0 = bufs.ev[0];
    child0.set(grid); child0[i] = F;
    const prc0 = probe(P, st, child0, budget, depth <= 2 ? 60 : 16);
    const ok0 = prc0 !== 'contradiction';
    score = Math.min(score, ok0 ? base - unknownsOf(child0) : base + 1);
    if (st.work > budget) { st.out = true; return null; }
    const child1 = bufs.ev[1];
    child1.set(grid); child1[i] = E;
    const prc1 = probe(P, st, child1, budget, depth <= 2 ? 60 : 16);
    const ok1 = prc1 !== 'contradiction';
    score = Math.min(score, ok1 ? base - unknownsOf(child1) : base + 1);
    if (st.work > budget) { st.out = true; return null; }
    if (bestI === -1 || score > bestScore) {
      bestI = i; bestScore = score;
      bOk0 = ok0; bOk1 = ok1; bSol0 = prc0 === 'solved'; bSol1 = prc1 === 'solved';
      bufs.best[0].set(child0);
      bufs.best[1].set(child1);
    }
  }
  if (bestI === -1) return null;
  const order = bOk0 === bOk1 ? [0, 1] : (bOk0 ? [0, 1] : [1, 0]);
  for (const s of order) {
    if (s === 0 ? !bOk0 : !bOk1) continue;
    const child = bufs.best[s];
    if (s === 0 ? bSol0 : bSol1) return child;
    const sol = dfs(P, st, child, budget, depth + 1);
    if (sol) return sol;
    if (st.out) return null;
  }
  return null;
}

function solveV1(P, budget) {
  const st = makeState(P);
  const grid = new Int8Array(P.W * P.H);
  const pr = probe(P, st, grid, budget, 100000);
  let partial = grid.slice();
  if (pr === 'solved' && verifyGrid(P, grid)) return { solved: true, grid, work: st.work };
  if (pr === 'contradiction' || st.out) return { solved: false, grid: partial, work: st.work };
  const sol = dfs(P, st, grid.slice(), budget, 0);
  if (sol && verifyGrid(P, sol)) return { solved: true, grid: sol, work: st.work };
  return { solved: false, grid: partial, work: st.work };
}

// ---------- SAT engine: order-encoded automaton line constraints + CDCL ----------
// Line automaton states 0..M (M = sum(blocks)+k): S0=0, block j contributes
// T_{j,1..bj} then Sj. Order vars o[i][m] <=> state after i cells >= m, created
// only for reachable m (ragged). Clauses: monotonicity, delta bounds, forward
// valid/invalid transitions, reverse x-forcing. Small reasons -> strong nogoods.
const TRUE = 1, FALSE = -1, UNDEF = 0;
const lit = (v, neg) => (v << 1) | (neg ? 1 : 0);

class CNF {
  // Flat clause storage: data holds [size, lits...] records back to back.
  // (665k JS arrays cost ~100MB of heap; the flat form is ~12MB external.)
  constructor() { this.nVars = 0; this.data = new Int32Array(1 << 20); this.len = 0; this.nClauses = 0; this.nBinary = 0; }
  newVar() { return this.nVars++; }
  // Append clause src[0..n0) (deduped, tautologies dropped). src is scratch.
  addFrom(src, n0) {
    let n = 0;
    outer: for (let i = 0; i < n0; i++) {
      const l = src[i];
      for (let j = 0; j < n; j++) {
        if (src[j] === l) continue outer;
        if (src[j] === (l ^ 1)) return;
      }
      src[n++] = l;
    }
    if (n === 0) return;
    const need = this.len + 1 + n;
    if (need > this.data.length) {
      let cap = this.data.length;
      while (cap < need) cap += cap >> 1;
      const nd = new Int32Array(cap);
      nd.set(this.data);
      this.data = nd;
    }
    this.data[this.len++] = n;
    for (let i = 0; i < n; i++) this.data[this.len++] = src[i];
    this.nClauses++;
    if (n === 2) this.nBinary++;
  }
}

function encodeLine(cnf, cells, clue, enc) {
  const L = cells.length, k = clue.length;
  const scr = new Int32Array(8);
  if (k === 0) { for (const c of cells) { scr[0] = lit(c, true); cnf.addFrom(scr, 1); } return; }
  // placement-only encoding: block-start vars + order vars, no automaton.
  if (enc && enc.includes('ponly')) {
    const bigScr = new Int32Array(1024);
    const addBig = (lits) => { for (let i = 0; i < lits.length; i++) bigScr[i] = lits[i]; cnf.addFrom(bigScr, lits.length); };
    const addC2 = (a, b, c) => { let m = 0; if (a !== undefined) scr[m++] = a; if (b !== undefined) scr[m++] = b; if (c !== undefined) scr[m++] = c; cnf.addFrom(scr, m); };
    // start bounds per block (1-indexed j)
    const sMin = new Int32Array(k + 2), sMax = new Int32Array(k + 2);
    for (let j = 1; j <= k; j++) {
      let pre = 0; for (let t = 1; t < j; t++) pre += clue[t - 1] + 1;
      let suf = 0; for (let t = j; t <= k; t++) suf += clue[t - 1] + 1;
      sMin[j] = pre; sMax[j] = L - suf + 1;
    }
    // g[j][s] for s in (sMin[j], sMax[j]]: start(j) >= s. g[sMin]=CT, g[sMax+1]=CF.
    const CT2 = -1, CF2 = -2;
    const gBase = new Int32Array(k + 2);
    for (let j = 1; j <= k; j++) { gBase[j] = cnf.nVars; cnf.nVars += Math.max(0, sMax[j] - sMin[j]); }
    const G = (j, s) => {
      if (s <= sMin[j]) return CT2;
      if (s > sMax[j]) return CF2;
      return gBase[j] + (s - sMin[j] - 1);
    };
    const GL = (j, s, neg) => {
      const v = G(j, s);
      if (v === CT2) return neg ? CF2 : CT2;
      if (v === CF2) return neg ? CT2 : CF2;
      return lit(v, neg);
    };
    const addG = (a, b, c) => {
      if (a === CT2 || b === CT2 || c === CT2) return;
      let m = 0;
      if (a !== CF2 && a !== undefined) scr[m++] = a;
      if (b !== CF2 && b !== undefined) scr[m++] = b;
      if (c !== CF2 && c !== undefined) scr[m++] = c;
      cnf.addFrom(scr, m);
    };
    // monotonicity g[j][s] -> g[j][s-1]
    for (let j = 1; j <= k; j++) for (let s = sMin[j] + 2; s <= sMax[j]; s++) addG(GL(j, s, true), GL(j, s - 1, false));
    // ordering: start(j+1) >= start(j) + len(j) + 1  <=>  g[j][s] -> g[j+1][s+d]
    for (let j = 1; j < k; j++) {
      const d = clue[j - 1] + 1;
      for (let s = sMin[j] + 1; s <= sMax[j]; s++) addG(GL(j, s, true), GL(j + 1, s + d, false));
    }
    // st[j][s] <-> g[j][s] & ~g[j][s+1]
    const stOf = [];
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const starts = [];
      for (let s = sMin[j]; s <= sMax[j]; s++) {
        const st = cnf.newVar();
        starts.push([s, st]);
        addG(lit(st, true), GL(j, s, false));
        addG(lit(st, true), GL(j, s + 1, true));
        addG(lit(st, false), GL(j, s, true), GL(j, s + 1, false));
        for (let t = 0; t < len; t++) addC2(lit(st, true), lit(cells[s + t], false));
        if (s > 0) addC2(lit(st, true), lit(cells[s - 1], true));
        if (s + len < L) addC2(lit(st, true), lit(cells[s + len], true));
      }
      stOf.push(starts);
      const alo = starts.map(([, v]) => lit(v, false));
      if (alo.length > 1) addBig(alo);
      else if (alo.length === 1) addC2(alo[0]);
    }
    // covering: x_i -> some placement covering i
    for (let i = 0; i < L; i++) {
      const cov = [lit(cells[i], true)];
      for (let j = 1; j <= k; j++) {
        const len = clue[j - 1];
        for (const [s, st] of stOf[j - 1]) if (s <= i && i < s + len) cov.push(lit(st, false));
      }
      if (cov.length > 1) addBig(cov);
      else addC2(lit(cells[i], true));
    }
    // gap support: x_i empty -> every block starts outside [i-len+1, i]
    for (let i = 0; i < L; i++) {
      for (let j = 1; j <= k; j++) {
        const len = clue[j - 1];
        addG(lit(cells[i], false), GL(j, i + 1, false), GL(j, i - len + 1, true));
      }
    }
    return;
  }
  const M = clue.reduce((a, b) => a + b, 0) + k;
  // Automaton states 0..M: state 0 = before block 1; each block contributes
  // bj filled-states then one separator state. Accepting: M-1 and M.
  // fValid[q]: filled transition q->q+1 exists. eValid[q]/eDelta[q]: empty
  // transition q->q+eDelta exists (eDelta=1 only at block-end states).
  const isS = new Uint8Array(M + 1), fValid = new Uint8Array(M + 1);
  const eValid = new Uint8Array(M + 1), eDelta = new Uint8Array(M + 1);
  isS[0] = 1; fValid[0] = 1; eValid[0] = 1;
  let idx = 0;
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let t = 1; t <= b; t++) {
      idx++;
      if (t < b) { fValid[idx] = 1; eValid[idx] = 0; }
      else { fValid[idx] = 0; eValid[idx] = 1; eDelta[idx] = 1; }
    }
    idx++;
    isS[idx] = 1; eValid[idx] = 1; eDelta[idx] = 0;
    fValid[idx] = j < k - 1 ? 1 : 0;
  }
  // reachable state range per position (transition-aware forward/backward DP)
  const lo = new Int32Array(L + 1), hi = new Int32Array(L + 1);
  const fwd = new Uint8Array((L + 1) * (M + 1));
  const bwd = new Uint8Array((L + 1) * (M + 1));
  {
    fwd[0] = 1;
    for (let i = 0; i < L; i++) for (let q = 0; q <= M; q++) {
      if (!fwd[i * (M + 1) + q]) continue;
      if (fValid[q]) fwd[(i + 1) * (M + 1) + q + 1] = 1;
      if (eValid[q]) fwd[(i + 1) * (M + 1) + q + eDelta[q]] = 1;
    }
    bwd[L * (M + 1) + M] = 1; bwd[L * (M + 1) + M - 1] = 1;
    for (let i = L - 1; i >= 0; i--) for (let q = 0; q <= M; q++) {
      if (fValid[q] && bwd[(i + 1) * (M + 1) + q + 1]) bwd[i * (M + 1) + q] = 1;
      if (eValid[q] && bwd[(i + 1) * (M + 1) + q + eDelta[q]]) bwd[i * (M + 1) + q] = 1;
    }
    for (let i = 0; i <= L; i++) {
      let l = M + 1, h = -1;
      for (let q = 0; q <= M; q++) if (fwd[i * (M + 1) + q] && bwd[i * (M + 1) + q]) { if (q < l) l = q; if (q > h) h = q; }
      lo[i] = l; hi[i] = h;
    }
  }
  // order vars o[i][m] for lo[i] < m <= hi[i]; outside constants: CT (true) / CF (false)
  const CT = -1, CF = -2;
  const oBase = new Int32Array(L + 1);
  for (let i = 0; i <= L; i++) {
    oBase[i] = cnf.nVars;
    cnf.nVars += Math.max(0, hi[i] - lo[i]);
  }
  const O = (i, m) => {
    if (m <= lo[i]) return CT;
    if (m > hi[i]) return CF;
    return oBase[i] + (m - lo[i] - 1);
  };
  const addC = (a, b, c, d) => {
    if (a === CT || b === CT || c === CT || d === CT) return;
    let m = 0;
    if (a !== CF && a !== undefined) scr[m++] = a;
    if (b !== CF && b !== undefined) scr[m++] = b;
    if (c !== CF && c !== undefined) scr[m++] = c;
    if (d !== CF && d !== undefined) scr[m++] = d;
    cnf.addFrom(scr, m);
  };
  const OL = (i, m, neg) => {
    const v = O(i, m);
    if (v === CT) return neg ? CF : CT;
    if (v === CF) return neg ? CT : CF;
    return lit(v, neg);
  };
  // monotonicity: o[i][m] -> o[i][m-1]
  for (let i = 0; i <= L; i++) for (let m = 2; m <= M; m++) {
    addC(OL(i, m, true), OL(i, m - 1, false));
  }
  // accepting: state(L) >= M-1
  addC(OL(L, M - 1, false));
  for (let i = 0; i < L; i++) {
    const x = cells[i];
    // delta bounds: state(i) <= state(i+1) <= state(i)+1
    for (let m = 1; m <= M; m++) addC(OL(i, m, true), OL(i + 1, m, false));
    for (let m = 2; m <= M; m++) addC(OL(i + 1, m, true), OL(i, m - 1, false));
    // forward transition clauses (head = negation of "state(i)=q")
    for (let q = 0; q <= M; q++) {
      const h0 = OL(i, q, true), h1 = OL(i, q + 1, false);
      if (!fValid[q]) addC(h0, h1, lit(x, true));
      else addC(h0, h1, lit(x, true), OL(i + 1, q + 1, false));
      if (!eValid[q]) addC(h0, h1, lit(x, false));
      else if (eDelta[q] === 0) addC(h0, h1, lit(x, false), OL(i + 1, q + 1, true));
      else addC(h0, h1, lit(x, false), OL(i + 1, q + 1, false));
    }
    // reverse x-forcing: state(i+1)=q determines x (separator states <- empty)
    for (let q = 1; q <= M; q++) {
      const h0 = OL(i + 1, q, true), h1 = OL(i + 1, q + 1, false);
      if (isS[q]) addC(h0, h1, lit(x, true));
      else addC(h0, h1, lit(x, false));
    }
    addC(OL(i + 1, 1, false), lit(x, true));
  }
  // ---------- round-6 encoding upgrades (opt-in via enc string) ----------
  const hasEnc = (t) => !!enc && enc.includes(t);
  const reach = (i, q) => q >= 0 && q <= M && fwd[i * (M + 1) + q] && bwd[i * (M + 1) + q];
  const bigScr = new Int32Array(1024);
  const addBig = (lits) => { for (let i = 0; i < lits.length; i++) bigScr[i] = lits[i]; cnf.addFrom(bigScr, lits.length); };
  // explicit state vars s[i][q] (preserves reachable-set holes that order
  // vars cannot): definition vs order vars + successor/predecessor support.
  let sIdx = null;
  if (hasEnc('state')) {
    sIdx = new Int32Array((L + 1) * (M + 1)).fill(-1);
    for (let i = 0; i <= L; i++) for (let q = 0; q <= M; q++) {
      if (!reach(i, q)) continue;
      const sv = cnf.newVar();
      sIdx[i * (M + 1) + q] = sv;
      addC(lit(sv, true), OL(i, q, false));
      addC(lit(sv, true), OL(i, q + 1, true));
      addC(lit(sv, false), OL(i, q, true), OL(i, q + 1, false));
    }
    const S = (i, q) => (q >= 0 && q <= M ? sIdx[i * (M + 1) + q] : -1);
    for (let i = 0; i <= L; i++) {
      const alo = [];
      for (let q = 0; q <= M; q++) { const sv = S(i, q); if (sv >= 0) alo.push(lit(sv, false)); }
      if (alo.length > 1) addBig(alo);
    }
    for (let i = 0; i < L; i++) {
      const x = cells[i];
      for (let q = 0; q <= M; q++) {
        const sv = S(i, q);
        if (sv < 0) continue;
        if (!fValid[q]) addC(lit(sv, true), lit(x, true));
        else {
          const ns = S(i + 1, q + 1);
          if (ns >= 0) addC(lit(sv, true), lit(x, true), lit(ns, false));
          else addC(lit(sv, true), lit(x, true));
        }
        if (!eValid[q]) addC(lit(sv, true), lit(x, false));
        else {
          const ns = S(i + 1, q + eDelta[q]);
          if (ns >= 0) addC(lit(sv, true), lit(x, false), lit(ns, false));
          else addC(lit(sv, true), lit(x, false));
        }
        // successor support: s[i][q] -> some reachable successor
        const succ = [];
        if (fValid[q] && S(i + 1, q + 1) >= 0) succ.push(lit(S(i + 1, q + 1), false));
        if (eValid[q] && S(i + 1, q + eDelta[q]) >= 0) succ.push(lit(S(i + 1, q + eDelta[q]), false));
        if (succ.length) addBig([lit(sv, true), ...succ]);
        else addC(lit(sv, true));
      }
      // predecessor support: s[i+1][q'] -> some reachable predecessor
      for (let q2 = 0; q2 <= M; q2++) {
        const sv2 = S(i + 1, q2);
        if (sv2 < 0) continue;
        const pred = [];
        if (q2 >= 1 && S(i, q2 - 1) >= 0 && (fValid[q2 - 1] || (eValid[q2 - 1] && eDelta[q2 - 1] === 1))) pred.push(lit(S(i, q2 - 1), false));
        if (S(i, q2) >= 0 && eValid[q2] && eDelta[q2] === 0) pred.push(lit(S(i, q2), false));
        if (pred.length) addBig([lit(sv2, true), ...pred]);
        else addC(lit(sv2, true));
      }
    }
  }
  // placement (block-start) channeling: st[j][s] <-> state(s)=S_{j-1} & x_s,
  // st forces its block cells + flanking empties; every filled cell must be
  // covered by some placement; at most one start per block.
  if (hasEnc('place')) {
    const Sj = new Int32Array(k + 1);
    for (let j = 1; j <= k; j++) Sj[j] = Sj[j - 1] + clue[j - 1] + 1;
    const stVars = []; // per block: array of [s, var]
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1], q0 = Sj[j - 1], qEnd = Sj[j] - 1;
      const starts = [];
      for (let s = 0; s + len <= L; s++) {
        if (!reach(s, q0) || !reach(s + len, qEnd)) continue;
        const st = cnf.newVar();
        starts.push([s, st]);
        addC(lit(st, true), OL(s, q0, false));
        addC(lit(st, true), OL(s, q0 + 1, true));
        addC(lit(st, true), lit(cells[s], false));
        addC(lit(st, false), OL(s, q0, true), OL(s, q0 + 1, false), lit(cells[s], true));
        for (let t = 1; t < len; t++) addC(lit(st, true), lit(cells[s + t], false));
        if (s > 0) addC(lit(st, true), lit(cells[s - 1], true));
        if (s + len < L) addC(lit(st, true), lit(cells[s + len], true));
      }
      stVars.push(starts);
      // at most one start per block (sequential counter)
      if (starts.length > 1) {
        const vs = starts.map(([, v]) => v);
        const sv = [];
        for (let i = 0; i < vs.length - 1; i++) sv.push(cnf.newVar());
        addC(lit(vs[0], true), lit(sv[0], false));
        for (let i = 1; i < vs.length - 1; i++) {
          addC(lit(vs[i], true), lit(sv[i], false));
          addC(lit(sv[i - 1], true), lit(sv[i], false));
          addC(lit(vs[i], true), lit(sv[i - 1], true));
        }
        addC(lit(vs[vs.length - 1], true), lit(sv[sv.length - 1], true));
      }
    }
    // covering: x_i -> some placement covering i
    for (let i = 0; i < L; i++) {
      const cov = [lit(cells[i], true)];
      for (let j = 1; j <= k; j++) {
        const len = clue[j - 1];
        for (const [s, st] of stVars[j - 1]) if (s <= i && i < s + len) cov.push(lit(st, false));
      }
      if (cov.length > 1) addBig(cov);
      else addC(lit(cells[i], true));
    }
    // gap support via state vars: empty cell -> state(i) is an e-state
    if (sIdx) {
      for (let i = 0; i < L; i++) {
        const sup = [lit(cells[i], false)];
        for (let q = 0; q <= M; q++) {
          if (!eValid[q]) continue;
          const sv = sIdx[i * (M + 1) + q];
          if (sv >= 0) sup.push(lit(sv, false));
        }
        if (sup.length > 1) addBig(sup);
      }
    }
  }
  // cardinality: exactly sum(clue) filled cells (sequential counters both ways)
  if (hasEnc('card')) {
    const S = clue.reduce((a, b) => a + b, 0);
    const atMost = (litsArr, kk) => {
      const n = litsArr.length;
      if (kk >= n) return;
      if (kk <= 0) { for (const l of litsArr) addC(l ^ 1); return; }
      const sv = [];
      for (let i = 0; i < n - 1; i++) { const row = []; for (let j = 0; j < kk; j++) row.push(cnf.newVar()); sv.push(row); }
      addC(litsArr[0] ^ 1, lit(sv[0][0], false));
      for (let j = 1; j < kk; j++) addC(lit(sv[0][j], true));
      for (let i = 1; i < n - 1; i++) {
        addC(litsArr[i] ^ 1, lit(sv[i][0], false));
        addC(lit(sv[i - 1][0], true), lit(sv[i][0], false));
        for (let j = 1; j < kk; j++) {
          addC(litsArr[i] ^ 1, lit(sv[i - 1][j - 1], true), lit(sv[i][j], false));
          addC(lit(sv[i - 1][j], true), lit(sv[i][j], false));
        }
        addC(litsArr[i] ^ 1, lit(sv[i - 1][kk - 1], true));
      }
      addC(litsArr[n - 1] ^ 1, lit(sv[n - 2][kk - 1], true));
    };
    atMost(cells.map((c) => lit(c, false)), S);
    atMost(cells.map((c) => lit(c, true)), L - S);
  }
}

function buildCNF(P, enc) {
  const cnf = new CNF();
  const cellVar = new Int32Array(P.W * P.H);
  for (let i = 0; i < P.W * P.H; i++) cellVar[i] = cnf.newVar();
  const rowCells = [], colCells = [];
  for (let y = 0; y < P.H; y++) {
    rowCells.length = 0;
    for (let x = 0; x < P.W; x++) rowCells.push(cellVar[y * P.W + x]);
    encodeLine(cnf, rowCells, P.rows[y], enc);
  }
  for (let x = 0; x < P.W; x++) {
    colCells.length = 0;
    for (let y = 0; y < P.H; y++) colCells.push(cellVar[y * P.W + x]);
    encodeLine(cnf, colCells, P.cols[x], enc);
  }
  return { cnf, cellVar };
}

function lineMarginals(L, clue) {
  const k = clue.length;
  const out = new Float64Array(L);
  if (k === 0) return out;
  const W1 = L + 1;
  const F = new Float64Array((k + 1) * W1), B = new Float64Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) F[i] = 1;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 0; i <= L; i++) {
      let c = i > 0 ? F[j * W1 + i - 1] : 0;
      const s = i - len;
      if (s >= 0) c += j === 1 ? F[s] : (s >= 1 ? F[(j - 1) * W1 + s - 1] : 0);
      F[j * W1 + i] = c;
    }
  }
  for (let i = 0; i <= L; i++) B[k * W1 + i] = 1;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L; i >= 0; i--) {
      let c = i < L ? B[j * W1 + i + 1] : 0;
      const e = i + len;
      if (e <= L) c += j === k - 1 ? B[(j + 1) * W1 + e] : (e < L ? B[(j + 1) * W1 + e + 1] : 0);
      B[j * W1 + i] = c;
    }
  }
  const total = F[k * W1 + L];
  if (total <= 0) return out;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let s = 0; s + len <= L; s++) {
      const left = j === 1 ? F[s] : (s >= 1 ? F[(j - 1) * W1 + s - 1] : 0);
      const e = s + len;
      const right = j === k ? B[k * W1 + e] : (e < L ? B[j * W1 + e + 1] : 0);
      const w = (left * right) / total;
      if (w > 0) for (let i = s; i < e; i++) out[i] += w;
    }
  }
  return out;
}

function countPlacements(L, clue) {
  const k = clue.length;
  if (k === 0) return 1;
  const W1 = L + 1;
  const F = new Float64Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) F[i] = 1;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 0; i <= L; i++) {
      let c = i > 0 ? F[j * W1 + i - 1] : 0;
      const s = i - len;
      if (s >= 0) c += j === 1 ? F[s] : (s >= 1 ? F[(j - 1) * W1 + s - 1] : 0);
      F[j * W1 + i] = Math.min(c, 1e15);
    }
  }
  return F[k * W1 + L];
}

// ---------- CDCL solver (MiniSat-style, Glucose restarts, probing, LA probing, vivify) ----------
// ArrayBuffer free-list: solver instances cycle through attempts; reusing
// buffers keeps allocator fragmentation (and peak RSS) down.
const bufFree = [];
let bufFreeBytes = 0;
function allocTyped(Ctor, n) {
  const bytes = n * Ctor.BYTES_PER_ELEMENT;
  for (let i = 0; i < bufFree.length; i++) {
    const b = bufFree[i];
    if (b.byteLength >= bytes && b.byteLength < bytes * 2 + 4096) {
      bufFree.splice(i, 1);
      bufFreeBytes -= b.byteLength;
      const v = new Ctor(b, 0, n);
      v.fill(0);
      return v;
    }
  }
  return new Ctor(n);
}
function freeBuf(ta) {
  if (!ta || !ta.buffer) return;
  const b = ta.buffer;
  if (bufFreeBytes + b.byteLength > 0 * 1048576) { try { b.transfer(0); } catch {} return; }
  bufFree.push(b);
  bufFreeBytes += b.byteLength;
}
class CDCL {
  constructor(cnf, opts = {}) {
    const n = cnf.nVars;
    this.nVars = n;
    this.assigns = allocTyped(Int8Array, n); // 0 undef, 1 var true, 2 var false
    this.level = allocTyped(Int32Array, n);
    this.reason = allocTyped(Int32Array, n).fill(-1);
    this.phase = allocTyped(Int8Array, n);
    this.activity = allocTyped(Float64Array, n);
    this.seen = allocTyped(Uint8Array, n);
    this.trail = allocTyped(Int32Array, n); this.trailLen = 0;
    this.trailLim = [];
    this.qhead = 0;
    this.ok = true;
    this.conflicts = 0; this.decisions = 0; this.propagations = 0;
    this.maxTrail = 0; this.lvl0Max = 0;
    this.varInc = 1; this.claInc = 1;
    this.varDecay = opts.varDecay ?? 0.95;
    this.invVarDecay = 1 / this.varDecay;
    this.keepLbd = opts.keepLbd;
    // CHB (conflict-history-based) branching, optional.
    this.chb = !!opts.chb;
    this.chbAlpha = 0.4;
    this.chbScore = this.chb ? allocTyped(Float64Array, n) : null;
    this.chbLast = this.chb ? allocTyped(Int32Array, n) : null;
    this.cellVarsArr = opts.cellVars ? Array.from(opts.cellVars) : null;
    this.cellVarSet = opts.cellVars ? new Set(opts.cellVars) : null;
    this.probeRank = null;
    if (opts.probeOrder && opts.cellVars) {
      this.probeRank = allocTyped(Int32Array, n);
      opts.probeOrder.forEach((v, i) => { this.probeRank[v] = i; });
    }
    if (opts.initPhase) for (let v = 0; v < n; v++) this.phase[v] = opts.initPhase[v];
    // clause pool: [size, learnt?, lbd, activityBits, lits...]
    // Pre-sized to the CNF plus learnt headroom (no doubling copies).
    this.pool = allocTyped(Int32Array, cnf.len + 3 * cnf.nClauses - 6 * (cnf.nBinary || 0) + (1 << 17));
    this.poolF = new Float32Array(this.pool.buffer);
    this.poolLen = 0;
    this.learnts = [];
    // Watch / implication lists live in two flat arenas (per-lit segment
    // offset/len/cap). One Int32Array per literal cost ~460k JS objects.
    this.wArena = allocTyped(Int32Array, Math.max(1 << 16, Math.floor(3.6 * Math.max(1, cnf.nClauses - (cnf.nBinary || 0))))); this.wArenaLen = 0;
    this.wOff = allocTyped(Int32Array, 2 * n).fill(-1);
    this.wLen = allocTyped(Int32Array, 2 * n);
    this.wCap = allocTyped(Int32Array, 2 * n);
    this.iArena = allocTyped(Int32Array, Math.max(1 << 16, Math.floor(3.6 * Math.max(1, cnf.nBinary || 0)))); this.iArenaLen = 0;
    this.iOff = allocTyped(Int32Array, 2 * n).fill(-1);
    this.iLen = allocTyped(Int32Array, 2 * n);
    this.iCap = allocTyped(Int32Array, 2 * n);
    // VSIDS heap
    this.heap = allocTyped(Int32Array, n);
    this.heapPos = allocTyped(Int32Array, n);
    for (let v = 0; v < n; v++) { this.heap[v] = v; this.heapPos[v] = v; }
    this.heapSize = n;
    if (this.chb && this.probeRank) {
      const nc = Math.max(1, this.cellVarsArr.length);
      for (const v of this.cellVarsArr) this.chbScore[v] = 1e-3 * (1 - this.probeRank[v] / nc);
      for (let i = (n >> 1) - 1; i >= 0; i--) this.heapDown(i);
    }
    if (opts.actSeed && this.probeRank) {
      const nc = Math.max(1, this.cellVarsArr.length);
      for (const v of this.cellVarsArr) this.activity[v] = opts.actSeed * (1 - this.probeRank[v] / nc);
      for (let i = (n >> 1) - 1; i >= 0; i--) this.heapDown(i);
    }
    for (let p = 0; p < cnf.len;) {
      const sz = cnf.data[p];
      if (sz === 1) { if (!this.enqueue(cnf.data[p + 1])) this.ok = false; }
      else this.addClauseFlat(cnf.data, p + 1, sz, false);
      p += 1 + sz;
    }
    if (this.ok) { const c = this.propagate(); if (c !== -1) this.ok = false; }
    this.lastProbe = allocTyped(Int32Array, n).fill(-1000000000);
    this.searchStarted = false;
    // Probe implication marks (epoch per literal) + reusable lit lists.
    this.pmMark = allocTyped(Int32Array, 2 * n);
    this.pmEpoch = 0;
    this.pmListA = [];
    this.pmListB = [];
  }
  // Release backing stores promptly (attempts allocate ~60MB external each;
  // detached buffers return memory without waiting for GC).
  dispose() {
    freeBuf(this.pool); freeBuf(this.wArena); freeBuf(this.iArena);
    freeBuf(this.wOff); freeBuf(this.wLen); freeBuf(this.wCap);
    freeBuf(this.iOff); freeBuf(this.iLen); freeBuf(this.iCap);
    freeBuf(this.level); freeBuf(this.reason); freeBuf(this.heap); freeBuf(this.heapPos);
    freeBuf(this.activity); freeBuf(this.assigns); freeBuf(this.phase); freeBuf(this.seen);
    freeBuf(this.chbScore); freeBuf(this.chbLast); freeBuf(this.targetPhase);
    freeBuf(this.pmMark); freeBuf(this.lastProbe); freeBuf(this.probeRank); freeBuf(this.trail);
    this.learnts = []; this.trailLim = [];
  }
  poolPush(x) {
    if (this.poolLen >= this.pool.length) {
      const np = allocTyped(Int32Array, this.pool.length + (this.pool.length >> 1) + 1024);
      np.set(this.pool);
      freeBuf(this.pool);
      this.pool = np;
      this.poolF = new Float32Array(np.buffer);
    }
    this.pool[this.poolLen++] = x;
  }
  poolEnsure(extra) {
    if (this.poolLen + extra > this.pool.length) {
      const np = allocTyped(Int32Array, Math.max(this.pool.length + (this.pool.length >> 2) + 1024, this.poolLen + extra));
      np.set(this.pool);
      freeBuf(this.pool);
      this.pool = np;
      this.poolF = new Float32Array(np.buffer);
    }
  }
  litVal(p) {
    const a = this.assigns[p >> 1];
    if (a === UNDEF) return UNDEF;
    return a === ((p & 1) + 1) ? TRUE : FALSE;
  }
  enqueue(p, reasonOff = -1) {
    const v = p >> 1;
    const val = this.litVal(p);
    if (val !== UNDEF) return val === TRUE;
    this.assigns[v] = (p & 1) === 1 ? 2 : 1;
    this.level[v] = this.trailLim.length;
    this.reason[v] = reasonOff;
    this.trail[this.trailLen++] = (p);
    return true;
  }
  wPush(l, off, blocker) {
    const len = this.wLen[l];
    if (len + 2 > this.wCap[l]) {
      const ncap = Math.max(len + 2, this.wCap[l] + (this.wCap[l] >> 2), 4);
      if (this.wArenaLen + ncap > this.wArena.length) {
        let cap = this.wArena.length;
        while (cap < this.wArenaLen + ncap) cap += cap >> 2;
        const na = allocTyped(Int32Array, cap);
        na.set(this.wArena);
        freeBuf(this.wArena);
        this.wArena = na;
      }
      const noff = this.wArenaLen;
      this.wArenaLen += ncap;
      const ooff = this.wOff[l];
      if (ooff >= 0) this.wArena.set(this.wArena.subarray(ooff, ooff + len), noff);
      this.wOff[l] = noff;
      this.wCap[l] = ncap;
    }
    const b = this.wOff[l] + len;
    this.wArena[b] = off; this.wArena[b + 1] = blocker;
    this.wLen[l] = len + 2;
  }
  iPush(l, q, off) {
    const len = this.iLen[l];
    if (len + 2 > this.iCap[l]) {
      const ncap = Math.max(len + 2, this.iCap[l] + (this.iCap[l] >> 2), 4);
      if (this.iArenaLen + ncap > this.iArena.length) {
        let cap = this.iArena.length;
        while (cap < this.iArenaLen + ncap) cap += cap >> 1;
        const na = allocTyped(Int32Array, cap);
        na.set(this.iArena);
        freeBuf(this.iArena);
        this.iArena = na;
      }
      const noff = this.iArenaLen;
      this.iArenaLen += ncap;
      const ooff = this.iOff[l];
      if (ooff >= 0) this.iArena.set(this.iArena.subarray(ooff, ooff + len), noff);
      this.iOff[l] = noff;
      this.iCap[l] = ncap;
    }
    const b = this.iOff[l] + len;
    this.iArena[b] = q; this.iArena[b + 1] = off;
    this.iLen[l] = len + 2;
  }
  registerClause(off, size, learnt) {
    const l0 = this.pool[off + 4], l1 = this.pool[off + 5];
    if (size === 2) {
      this.iPush(l0 ^ 1, l1, off);
      this.iPush(l1 ^ 1, l0, off);
    } else {
      this.wPush(l0 ^ 1, off, l1);
      this.wPush(l1 ^ 1, off, l0);
    }
    if (learnt) this.learnts.push(off);
    return off;
  }
  addClause(lits, learnt) {
    const size = lits.length;
    this.poolEnsure(size + 4);
    const pool = this.pool;
    const off = this.poolLen;
    pool[off] = size;
    pool[off + 1] = learnt ? 1 : 0;
    pool[off + 2] = 0;
    pool[off + 3] = 0;
    for (let i = 0; i < size; i++) pool[off + 4 + i] = lits[i];
    this.poolLen = off + 4 + size;
    return this.registerClause(off, size, learnt);
  }
  addClauseFlat(data, start, size, learnt) {
    if (size === 2 && !learnt) {
      // CNF binary clauses live only in the implication arena; the reason
      // code -(2*other + (otherIsL0?0:1) + 2) preserves lit order.
      const l0 = data[start], l1 = data[start + 1];
      this.iPush(l0 ^ 1, l1, -(2 * l0 + 2));
      this.iPush(l1 ^ 1, l0, -(2 * l1 + 3));
      return -1;
    }
    this.poolEnsure(size + 4);
    const pool = this.pool;
    const off = this.poolLen;
    pool[off] = size;
    pool[off + 1] = learnt ? 1 : 0;
    pool[off + 2] = 0;
    pool[off + 3] = 0;
    for (let i = 0; i < size; i++) pool[off + 4 + i] = data[start + i];
    this.poolLen = off + 4 + size;
    return this.registerClause(off, size, learnt);
  }
  propagate() {
    const pool = this.pool;
    const assigns = this.assigns;
    const level = this.level, reason = this.reason, trail = this.trail;
    const iOff = this.iOff, iLen = this.iLen, wOff = this.wOff, wLenA = this.wLen, wCapA = this.wCap;
    const curLevel = this.trailLim.length;
    let props = this.propagations;
    let qhead = this.qhead, tLen = this.trailLen;
    let arena = this.wArena;
    while (qhead < tLen) {
      const p = trail[qhead++];
      props++;
      const iBase = iOff[p], imLen = iLen[p], iA = this.iArena;
      for (let i = 0; i < imLen; i += 2) {
        const q = iA[iBase + i];
        const qv = q >> 1;
        const a = assigns[qv];
        if (a === 0) {
          assigns[qv] = (q & 1) === 1 ? 2 : 1;
          level[qv] = curLevel;
          reason[qv] = iA[iBase + i + 1];
          trail[tLen++] = q;
        } else if (a !== ((q & 1) + 1)) {
          this.qhead = tLen; this.trailLen = tLen; this.propagations = props; this._conflQ = q; return iA[iBase + i + 1];
        }
      }
      const wBase = wOff[p];
      let wsLen = wLenA[p];
      let i = 0, j = 0;
      while (i < wsLen) {
        const blocker = arena[wBase + i + 1];
        const ba = assigns[blocker >> 1];
        if (ba === ((blocker & 1) + 1)) { if (j < i) { arena[wBase + j] = arena[wBase + i]; arena[wBase + j + 1] = blocker; } i += 2; j += 2; continue; }
        const off = arena[wBase + i];
        const size = pool[off];
        const base = off + 4;
        if (pool[base] === (p ^ 1)) { pool[base] = pool[base + 1]; pool[base + 1] = p ^ 1; }
        const first = pool[base];
        const fa = assigns[first >> 1];
        if (fa === ((first & 1) + 1)) {
          if (j < i) { arena[wBase + j] = off; } arena[wBase + j + 1] = first; i += 2; j += 2; continue;
        }
        let found = false;
        for (let k = 2; k < size; k++) {
          const lk = pool[base + k];
          const ka = assigns[lk >> 1];
          if (ka === 0 || ka === ((lk & 1) + 1)) {
            pool[base + 1] = lk; pool[base + k] = p ^ 1;
            const lk1 = lk ^ 1, wl = wLenA[lk1];
            if (wl + 2 <= wCapA[lk1]) {
              const wb = wOff[lk1] + wl;
              arena[wb] = off; arena[wb + 1] = first;
              wLenA[lk1] = wl + 2;
            } else {
              this.wPush(lk1, off, first);
              arena = this.wArena;
            }
            found = true; break;
          }
        }
        if (found) { i += 2; continue; }
        if (j < i) { arena[wBase + j] = off; arena[wBase + j + 1] = blocker; } i += 2; j += 2;
        if (fa !== 0) {
          if (j < i) while (i < wsLen) { arena[wBase + j] = arena[wBase + i]; arena[wBase + j + 1] = arena[wBase + i + 1]; i += 2; j += 2; }
          else { j = wsLen; i = wsLen; }
          wLenA[p] = j;
          this.qhead = tLen; this.trailLen = tLen;
          this.propagations = props;
          return off;
        }
        assigns[first >> 1] = (first & 1) === 1 ? 2 : 1;
        level[first >> 1] = curLevel;
        reason[first >> 1] = off;
        trail[tLen++] = first;
      }
      wLenA[p] = j;
    }
    this.qhead = qhead; this.trailLen = tLen;
    this.propagations = props;
    return -1;
  }
  bumpVar(v) {
    if (this.cellOnly && this.cellVarSet && !this.cellVarSet.has(v)) return;
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) {
      for (let i = 0; i < this.nVars; i++) this.activity[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    if (!this.chb && !this._deferHeap) this.heapUp(v);
  }
  scoreOf(v) { return this.chb ? this.chbScore[v] : this.activity[v]; }
  heapLess(a, b) { // true if a should be above b
    const aa = this.scoreOf(a), ab = this.scoreOf(b);
    return aa > ab || (aa === ab && a < b);
  }
  heapFix(v) {
    const i = this.heapPos[v];
    if (i < 0 || i >= this.heapSize) return;
    this.heapUp(v);
    this.heapDown(this.heapPos[v]);
  }
  heapUp(v) {
    let i = this.heapPos[v];
    if (i < 0 || i >= this.heapSize) return;
    const heap = this.heap, heapPos = this.heapPos;
    if (!this.chb) {
      const act = this.activity;
      while (i > 0) {
        const par = (i - 1) >> 1;
        const a = heap[i], b = heap[par];
        if (!(act[a] > act[b] || (act[a] === act[b] && a < b))) break;
        heap[i] = b; heap[par] = a;
        heapPos[a] = par; heapPos[b] = i;
        i = par;
      }
      return;
    }
    while (i > 0) {
      const par = (i - 1) >> 1;
      if (!this.heapLess(heap[i], heap[par])) break;
      const t = heap[i]; heap[i] = heap[par]; heap[par] = t;
      heapPos[heap[i]] = i; heapPos[heap[par]] = par;
      i = par;
    }
  }
  heapDown(i) {
    const heap = this.heap, heapPos = this.heapPos, hs = this.heapSize;
    if (!this.chb) {
      const act = this.activity;
      for (;;) {
        let l = 2 * i + 1, r = l + 1, best = i;
        if (l < hs) { const a = heap[l], b = heap[best]; if (act[a] > act[b] || (act[a] === act[b] && a < b)) best = l; }
        if (r < hs) { const a = heap[r], b = heap[best]; if (act[a] > act[b] || (act[a] === act[b] && a < b)) best = r; }
        if (best === i) break;
        const t = heap[i]; heap[i] = heap[best]; heap[best] = t;
        heapPos[heap[i]] = i; heapPos[heap[best]] = best;
        i = best;
      }
      return;
    }
    for (;;) {
      let l = 2 * i + 1, r = l + 1, best = i;
      if (l < hs && this.heapLess(heap[l], heap[best])) best = l;
      if (r < hs && this.heapLess(heap[r], heap[best])) best = r;
      if (best === i) break;
      const t = heap[i]; heap[i] = heap[best]; heap[best] = t;
      heapPos[heap[i]] = i; heapPos[heap[best]] = best;
      i = best;
    }
  }
  heapInsert(v) {
    if (this.heapPos[v] >= 0 && this.heapPos[v] < this.heapSize && this.heap[this.heapPos[v]] === v) return;
    const i = this.heapSize++;
    this.heap[i] = v; this.heapPos[v] = i;
    this.heapUp(v);
  }
  heapRebuild() {
    const n = this.nVars, heap = this.heap, heapPos = this.heapPos;
    for (let v = 0; v < n; v++) { heap[v] = v; heapPos[v] = v; }
    this.heapSize = n;
    for (let i = (n >> 1) - 1; i >= 0; i--) this.heapDown(i);
  }
  pickVar() {
    const heap = this.heap, heapPos = this.heapPos, act = this.activity, assigns = this.assigns;
    while (this.heapSize > 0) {
      const v = heap[0];
      this.heapSize--;
      if (this.heapSize > 0) {
        heap[0] = heap[this.heapSize]; heapPos[heap[0]] = 0;
        // inline heapDown(0) fast path
        if (!this.chb) {
          const hs = this.heapSize;
          let i = 0;
          for (;;) {
            let l = 2 * i + 1, r = l + 1, best = i;
            if (l < hs) { const a = heap[l], b = heap[best]; if (act[a] > act[b] || (act[a] === act[b] && a < b)) best = l; }
            if (r < hs) { const a = heap[r], b = heap[best]; if (act[a] > act[b] || (act[a] === act[b] && a < b)) best = r; }
            if (best === i) break;
            const t = heap[i]; heap[i] = heap[best]; heap[best] = t;
            heapPos[heap[i]] = i; heapPos[heap[best]] = best;
            i = best;
          }
        } else this.heapDown(0);
      }
      heapPos[v] = -1;
      if (assigns[v] === UNDEF) return v;
    }
    return -1;
  }
  cancelUntil(level) {
    if (this.trailLim.length <= level) return;
    const target = this.trailLim[level];
    const trail = this.trail, assigns = this.assigns, phase = this.phase, reason = this.reason;
    const heap = this.heap, heapPos = this.heapPos, act = this.activity;
    const defer = this._deferHeap;
    for (let i = this.trailLen - 1; i >= target; i--) {
      const v = trail[i] >> 1;
      phase[v] = assigns[v] === TRUE ? 1 : 0;
      assigns[v] = UNDEF;
      reason[v] = -1;
      if (defer) continue;
      // inline heapInsert + heapUp (hot path); heapPos<0 iff not in heap
      if (heapPos[v] < 0) {
        let hi = this.heapSize++;
        heap[hi] = v; heapPos[v] = hi;
        if (!this.chb) {
          while (hi > 0) {
            const par = (hi - 1) >> 1;
            const a = heap[hi], b = heap[par];
            if (!(act[a] > act[b] || (act[a] === act[b] && a < b))) break;
            heap[hi] = b; heap[par] = a;
            heapPos[a] = par; heapPos[b] = hi;
            hi = par;
          }
        } else this.heapUp(v);
      }
    }
    this.trailLen = target;
    this.trailLim.length = level;
    this.qhead = target;
  }
  analyze(conflOff) {
    // Scratch buffers reused across conflicts (callers consume `learnt`
    // before the next analyze call).
    const learnt = this.learntScratch || (this.learntScratch = []);
    learnt.length = 1;
    learnt[0] = 0;
    const seen = this.seen;
    const pool = this.pool, levelA = this.level, trail = this.trail, reasonA = this.reason;
    const curLvl = this.trailLim.length;
    const bumpAll = !this.bumpLearntOnly;
    const actA = this.activity, heapA = this.heap, heapPosA = this.heapPos;
    let varInc = this.varInc;
    const bumpFast = bumpAll && !this.cellOnly && !this.chb && !this._deferHeap;
    const heapSizeA = this.heapSize;
    let pathC = 0;
    let p = -1;
    let idx = this.trailLen - 1;
    let off = conflOff;
    do {
      let size, base = -1, bl0 = 0, bl1 = 0;
      if (off < 0) {
        const code = -off - 2;
        const other = code >> 1;
        const q2 = p === -1 ? this._conflQ : p;
        if ((code & 1) === 0) { bl0 = other; bl1 = q2; } else { bl0 = q2; bl1 = other; }
        size = 2;
      } else {
        if (pool[off + 1]) this.bumpClause(off);
        size = pool[off]; base = off + 4;
      }
      for (let k = 0; k < size; k++) {
        const q = base >= 0 ? pool[base + k] : (k === 0 ? bl0 : bl1);
        const v = q >> 1;
        if (p !== -1 && v === (p >> 1)) continue;
        if (!seen[v] && levelA[v] > 0) {
          seen[v] = 1;
          if (bumpFast) {
            actA[v] += varInc;
            if (actA[v] > 1e100) {
              for (let i2 = 0; i2 < this.nVars; i2++) actA[i2] *= 1e-100;
              this.varInc *= 1e-100;
              varInc = this.varInc;
            }
            let hi = heapPosA[v];
            if (hi >= 0 && hi < heapSizeA) {
              while (hi > 0) {
                const par = (hi - 1) >> 1;
                const a2 = heapA[hi], b2 = heapA[par];
                if (!(actA[a2] > actA[b2] || (actA[a2] === actA[b2] && a2 < b2))) break;
                heapA[hi] = b2; heapA[par] = a2;
                heapPosA[a2] = par; heapPosA[b2] = hi;
                hi = par;
              }
            }
          } else if (bumpAll) this.bumpVar(v);
          if (levelA[v] >= curLvl) pathC++;
          else learnt.push(q);
        }
      }
      while (!seen[trail[idx] >> 1]) idx--;
      p = trail[idx--];
      seen[p >> 1] = 0;
      pathC--;
      off = reasonA[p >> 1];
    } while (pathC > 0);
    learnt[0] = p ^ 1;
    // learnt minimization (recursive, MiniSat-style)
    const minimized = this.minimize(learnt);
    if (this.bumpLearntOnly) for (const l of minimized) this.bumpVar(l >> 1);
    if (this.chb) {
      const alpha = this.chbAlpha;
      for (const l of minimized) {
        const v = l >> 1;
        const gap = Math.max(1, this.conflicts - this.chbLast[v]);
        this.chbScore[v] = (1 - alpha) * this.chbScore[v] + alpha / gap;
        this.chbLast[v] = this.conflicts;
        this.heapFix(v);
      }
      if (this.chbAlpha > 0.06) this.chbAlpha = Math.max(0.06, this.chbAlpha - 1e-6);
    }
    let btLevel = 0, btIdx = 1;
    for (let i = 1; i < minimized.length; i++) {
      const lv = this.level[minimized[i] >> 1];
      if (lv > btLevel) { btLevel = lv; btIdx = i; }
    }
    if (minimized.length > 1) {
      const tmp = minimized[1]; minimized[1] = minimized[btIdx]; minimized[btIdx] = tmp;
    }
    // LBD: distinct decision levels (learnt is short; O(m^2) beats a Set)
    let lbd = 0;
    for (let i = 0; i < minimized.length; i++) {
      const lv = this.level[minimized[i] >> 1];
      let dup = false;
      for (let j = 0; j < i; j++) if (this.level[minimized[j] >> 1] === lv) { dup = true; break; }
      if (!dup) lbd++;
    }
    const out = this.analyzeOut || (this.analyzeOut = { learnt: null, btLevel: 0, lbd: 0 });
    out.learnt = minimized;
    out.btLevel = btLevel;
    out.lbd = lbd;
    return out;
  }
  minimize(learnt) {
    const seen = this.seen;
    if (learnt.length <= 2 || learnt.length > (this.minCap ?? 1000000)) {
      for (const l of learnt) seen[l >> 1] = 0;
      return learnt;
    }
    for (const l of learnt) seen[l >> 1] = 1;
    const out = this.minScratch || (this.minScratch = []);
    out.length = 1;
    out[0] = learnt[0];
    for (let i = 1; i < learnt.length; i++) {
      if (!this.litRedundant(learnt[i])) out.push(learnt[i]);
    }
    for (const l of learnt) seen[l >> 1] = 0;
    return out;
  }
  litRedundant(lit) {
    const stack = this.redStack || (this.redStack = []);
    const touched = this.redTouched || (this.redTouched = []);
    stack.length = 0;
    touched.length = 0;
    stack.push(lit);
    const seen = this.seen;
    const maxSteps = this.minSteps ?? 1000000;
    let steps = 0;
    let ok = true;
    while (stack.length) {
      if (++steps > maxSteps) { ok = false; break; }
      const p = stack.pop();
      const off = this.reason[p >> 1];
      if (off === -1) { ok = false; break; }
      let size, base = -1, other = 0;
      if (off < 0) { size = 2; other = (-off - 2) >> 1; }
      else { size = this.pool[off]; base = off + 4; }
      for (let k = 0; k < size; k++) {
        const q = base >= 0 ? this.pool[base + k] : (k === 0 ? p : other);
        const v = q >> 1;
        if (v === (p >> 1)) continue;
        if (!seen[v] && this.level[v] > 0) {
          if (this.reason[v] === -1) { ok = false; break; }
          seen[v] = 2; touched.push(v); stack.push(q);
        }
      }
      if (!ok) break;
    }
    for (const v of touched) seen[v] = 0;
    return ok;
  }
  bumpClause(off) {
    const F = this.poolF;
    F[off + 3] += this.claInc;
    if (F[off + 3] > 1e20) {
      for (const o of this.learnts) F[o + 3] *= 1e-20;
      this.claInc *= 1e-20;
    }
  }
  clauseActivity(off) {
    return this.poolF[off + 3];
  }
  locked(off) {
    const a = this.pool[off + 4], b = this.pool[off + 5];
    if (this.litVal(a) === TRUE && this.reason[a >> 1] === off) return true;
    if (this.pool[off] > 1 && this.litVal(b) === TRUE && this.reason[b >> 1] === off) return true;
    return false;
  }
  detachClause(off) {
    const l0 = this.pool[off + 4], l1 = this.pool[off + 5];
    if (this.pool[off] === 2) {
      for (const key of [l0 ^ 1, l1 ^ 1]) {
        const base = this.iOff[key], il = this.iLen[key], A = this.iArena;
        let j = 0;
        for (let i = 0; i < il; i += 2) if (A[base + i + 1] !== off) { A[base + j] = A[base + i]; A[base + j + 1] = A[base + i + 1]; j += 2; }
        this.iLen[key] = j;
      }
    } else {
      for (const key of [l0 ^ 1, l1 ^ 1]) {
        const base = this.wOff[key], wl = this.wLen[key], A = this.wArena;
        let j = 0;
        for (let i = 0; i < wl; i += 2) if (A[base + i] !== off) { A[base + j] = A[base + i]; A[base + j + 1] = A[base + i + 1]; j += 2; }
        this.wLen[key] = j;
      }
    }
  }
  reduceDB() {
    const ls = this.learnts;
    ls.sort((a, b) => {
      const la = this.pool[a + 2], lb = this.pool[b + 2];
      if (la !== lb) return lb - la;
      return this.clauseActivity(a) - this.clauseActivity(b);
    });
    const keep = [];
    const half = ls.length >> 1;
    for (let i = 0; i < ls.length; i++) {
      const off = ls[i];
      if (i < half && this.pool[off + 2] > (this.keepLbd ?? 2) && !this.locked(off)) this.detachClause(off);
      else keep.push(off);
    }
    this.learnts = keep;
  }
  removeClause(off) {
    this.detachClause(off);
    const li = this.learnts.indexOf(off);
    if (li >= 0) this.learnts.splice(li, 1);
  }
  // Transfer pool (shared across attempts of one big): flat records
  // [size, lbd, lits...] in pool.data, deduped by sorted-lits key, capped.
  // The old object-per-clause pool accumulated duplicates every attempt.
  exportToPool(pool, maxLbd = 6) {
    let scratch = this._expScratch || (this._expScratch = new Int32Array(4096));
    const pushRec = (src, start, size, lbd) => {
      if (size > scratch.length) this._expScratch = scratch = new Int32Array(size * 2);
      // dedupe key: 53-bit hash of sorted lits (deterministic; collisions
      // would only drop a pool clause, never affect soundness)
      let h1 = 2166136261 ^ size, h2 = 424673 ^ size;
      for (let i = 0; i < size; i++) scratch[i] = src[start + i];
      for (let i = 1; i < size; i++) { const x = scratch[i]; let j = i - 1; while (j >= 0 && scratch[j] > x) { scratch[j + 1] = scratch[j]; j--; } scratch[j + 1] = x; }
      for (let i = 0; i < size; i++) {
        h1 = Math.imul(h1 ^ scratch[i], 16777619);
        h2 = Math.imul(h2 ^ (scratch[i] + 0x9e3779b9), 2246822519);
      }
      const key = (h1 >>> 0) * 4294967296 + (h2 >>> 0);
      if (pool.keys.has(key)) return;
      pool.keys.add(key);
      const need = pool.len + 2 + size;
      if (need > pool.data.length) {
        let cap = pool.data.length;
        while (cap < need) cap *= 2;
        const nd = new Int32Array(cap);
        nd.set(pool.data);
        pool.data = nd;
      }
      pool.data[pool.len++] = size;
      pool.data[pool.len++] = lbd;
      for (let i = 0; i < size; i++) pool.data[pool.len++] = src[start + i];
      pool.count++;
    };
    // Level-0 assignments are derived facts the next instance must not lose:
    // export them as unit records (lbd 0 keeps them through the cap trim).
    const l0 = this.trailLim.length ? this.trailLim[0] : this.trailLen;
    for (let i = 0; i < l0; i++) pushRec(this.trail, i, 1, 0);
    for (const off of this.learnts) {
      const lbd = this.pool[off + 2];
      if (lbd > maxLbd) continue;
      pushRec(this.pool, off + 4, this.pool[off], lbd);
    }
    if (pool.count > 60000) {
      const recs = [];
      for (let p = 0; p < pool.len;) {
        const size = pool.data[p];
        recs.push({ start: p, size, lbd: pool.data[p + 1] });
        p += 2 + size;
      }
      recs.sort((a, b) => a.lbd - b.lbd || a.size - b.size || a.start - b.start);
      const keep = recs.slice(0, 60000);
      keep.sort((a, b) => a.start - b.start);
      const nd = new Int32Array(pool.data.length);
      let w = 0;
      const keys = new Set();
      for (const r of keep) {
        let h1 = 2166136261 ^ r.size, h2 = 424673 ^ r.size;
        for (let i = 0; i < r.size; i++) scratch[i] = pool.data[r.start + 2 + i];
        for (let i = 1; i < r.size; i++) { const x = scratch[i]; let j = i - 1; while (j >= 0 && scratch[j] > x) { scratch[j + 1] = scratch[j]; j--; } scratch[j + 1] = x; }
        for (let i = 0; i < r.size; i++) {
          h1 = Math.imul(h1 ^ scratch[i], 16777619);
          h2 = Math.imul(h2 ^ (scratch[i] + 0x9e3779b9), 2246822519);
        }
        keys.add((h1 >>> 0) * 4294967296 + (h2 >>> 0));
        nd[w++] = r.size;
        nd[w++] = r.lbd;
        for (let i = 0; i < r.size; i++) nd[w++] = pool.data[r.start + 2 + i];
      }
      pool.data = nd;
      pool.len = w;
      pool.count = keep.length;
      pool.keys = keys;
    }
  }
  // Search-state transfer across chunk boundaries: activities + phases +
  // varInc carry the VSIDS momentum a fresh instance would otherwise lose.
  exportState() {
    return {
      activity: Float64Array.from(this.activity),
      phase: Int8Array.from(this.phase),
      varInc: this.varInc,
      chbScore: this.chbScore ? Float64Array.from(this.chbScore) : null,
      chbLast: this.chbLast ? Int32Array.from(this.chbLast) : null,
      chbAlpha: this.chbAlpha,
    };
  }
  importState(s) {
    if (!s) return;
    this.activity.set(s.activity);
    this.phase.set(s.phase);
    this.varInc = s.varInc;
    if (this.chbScore && s.chbScore) { this.chbScore.set(s.chbScore); this.chbLast.set(s.chbLast); this.chbAlpha = s.chbAlpha; }
    for (let i = (this.nVars >> 1) - 1; i >= 0; i--) this.heapDown(i);
  }
  importLearnts(pool) {
    for (let p = 0; p < pool.len;) {
      const size = pool.data[p];
      if (size === 1) this.enqueue(pool.data[p + 2]);
      else {
        const off = this.addClauseFlat(pool.data, p + 2, size, true);
        this.pool[off + 2] = pool.data[p + 1];
      }
      p += 2 + size;
    }
    if (this.ok) {
      const confl = this.propagate();
      if (confl !== -1) this.ok = false;
    }
  }
  // Level-0 probing inprocessing: failed literals learn; common implications
  // become units; cell implications become binary nogoods.
  probeRound(candidates, propBudget) {
    this._deferHeap = true;
    try { return this._probeRoundInner(candidates, propBudget); }
    finally { this._deferHeap = false; this.heapRebuild(); }
  }
  _probeRoundInner(candidates, propBudget) {
    for (const v of candidates) this.lastProbe[v] = this.conflicts;
    const startProps = this.propagations;
    const probeSide = (l, list) => {
      const mark = this.trailLen;
      this.trailLim.push(mark);
      this.enqueue(l);
      const confl = this.propagate();
      if (confl !== -1) {
        this.conflicts++;
        const { learnt, btLevel, lbd } = this.analyze(confl);
        this.cancelUntil(btLevel);
        if (learnt.length === 1) {
          if (!this.enqueue(learnt[0])) return 'unsat';
        } else {
          const noff = this.addClause(learnt, true);
          this.pool[noff + 2] = lbd;
          this.enqueue(learnt[0], noff);
        }
        const c2 = this.propagate();
        if (c2 !== -1 && this.trailLim.length === 0) return 'unsat';
        if (c2 !== -1) this.cancelUntil(0);
        return 'failed';
      }
      list.length = 0;
      for (let i = mark; i < this.trailLen; i++) list.push(this.trail[i]);
      this.cancelUntil(0);
      return list;
    };
    for (const v of candidates) {
      if (this.propagations - startProps > propBudget) break;
      if (this.assigns[v] !== UNDEF) continue;
      let setA = null, setB = null, done = true;
      for (let s = 0; s < 2; s++) {
        if (this.assigns[v] !== UNDEF) { done = false; break; }
        const r = probeSide(lit(v, s === 1), s === 0 ? this.pmListA : this.pmListB);
        if (r === 'unsat') return 'unsat';
        if (s === 0) setA = r === 'failed' ? null : r;
        else setB = r === 'failed' ? null : r;
      }
      if (done && setA && setB) {
        if (this.probeBump) this.activity[v] += this.varInc * (1 + Math.log2(1 + setA.length * setB.length));
        const epoch = ++this.pmEpoch;
        for (const y of setB) this.pmMark[y] = epoch;
        // binary nogoods: v-side implications (cell vars, or all vars if nbAll)
        let nb = 0;
        for (const y of setA) {
          if ((y >> 1) === v) continue;
          if (nb < this.nbCap && (this.nbAll || (this.cellVarSet && this.cellVarSet.has(y >> 1)))) {
            this.addClause([lit(v, true), y], true); nb++;
          }
        }
        nb = 0;
        for (const y of setB) {
          if ((y >> 1) === v) continue;
          if (nb < this.nbCap && (this.nbAll || (this.cellVarSet && this.cellVarSet.has(y >> 1)))) {
            this.addClause([lit(v, false), y], true); nb++;
          }
        }
        // common implications -> level-0 units
        let units = 0;
        for (const y of setA) {
          if ((y >> 1) === v) continue;
          if (this.pmMark[y] === epoch && this.assigns[y >> 1] === UNDEF) {
            this.enqueue(y);
            units++;
          }
        }
        if (units > 0) {
          const c = this.propagate();
          if (c !== -1) return 'unsat';
        }
      }
    }
    return null;
  }
  // Subsumption + self-subsuming resolution over learnt clauses (level 0).
  subsumeRound(checkBudget) {
    const ls = this.learnts.slice();
    if (ls.length < 200) return null;
    const occ = new Map();
    for (let ci = 0; ci < ls.length; ci++) {
      const off = ls[ci], size = this.pool[off], base = off + 4;
      for (let i = 0; i < size; i++) {
        const l = this.pool[base + i];
        let a = occ.get(l);
        if (!a) occ.set(l, a = []);
        a.push(ci);
      }
    }
    const order = ls.map((off, ci) => ci).sort((a, b) => (this.pool[ls[a]] - this.pool[ls[b]]) || (ls[a] - ls[b]));
    const deleted = new Set();
    let checks = 0;
    const markEpoch = () => ++this.pmEpoch;
    for (const ci of order) {
      if (checks > checkBudget) break;
      const cOff = ls[ci];
      if (deleted.has(cOff)) continue;
      const cSize = this.pool[cOff], cBase = cOff + 4;
      // rarest literal of C
      let rareLit = -1, rareLen = Infinity;
      for (let i = 0; i < cSize; i++) {
        const l = this.pool[cBase + i];
        const len = occ.get(l).length;
        if (len < rareLen) { rareLen = len; rareLit = l; }
      }
      const ep = markEpoch();
      for (let i = 0; i < cSize; i++) this.pmMark[this.pool[cBase + i]] = ep;
      for (const di of occ.get(rareLit)) {
        if (di === ci) continue;
        const dOff = ls[di];
        if (deleted.has(dOff)) continue;
        const dSize = this.pool[dOff];
        if (dSize < cSize - 1) continue;
        checks += dSize;
        if (checks > checkBudget) break;
        const dBase = dOff + 4;
        let inC = 0, ssrLit = -1, ssrCount = 0;
        for (let i = 0; i < dSize; i++) {
          const l = this.pool[dBase + i];
          if (this.pmMark[l] === ep) inC++;
          else if (this.pmMark[l ^ 1] === ep) { ssrLit = l; ssrCount++; }
        }
        if (inC === cSize) {
          // C subsumes D (or duplicate): delete D
          if (!this.locked(dOff)) {
            this.detachClause(dOff);
            deleted.add(dOff);
          }
        } else if (ssrCount === 1 && inC === cSize - 1) {
          // self-subsuming resolution: remove ssrLit from D
          if (this.locked(dOff)) continue;
          const nl = [];
          for (let i = 0; i < dSize; i++) {
            const l = this.pool[dBase + i];
            if (l !== ssrLit) nl.push(l);
          }
          this.detachClause(dOff);
          deleted.add(dOff);
          if (nl.length === 1) {
            if (!this.enqueue(nl[0])) return 'unsat';
            const c = this.propagate();
            if (c !== -1) return 'unsat';
          } else if (nl.length >= 2) {
            const noff = this.addClause(nl, true);
            this.pool[noff + 2] = this.pool[dOff + 2];
          }
        }
      }
    }
    if (deleted.size) this.learnts = this.learnts.filter((o) => !deleted.has(o));
    return null;
  }
  // Depth-2 lookahead at level 0: for top candidate v, probe both sides;
  // pick u from the symmetric difference; probe all 4 (v,u) combos.
  // 4-way common implications become units; pairwise-common (over u) become
  // binary nogoods on v; failed combos learn via analyze.
  la2Round(propBudget) {
    this._deferHeap = true;
    try { return this._la2RoundInner(propBudget); }
    finally { this._deferHeap = false; this.heapRebuild(); }
  }
  _la2RoundInner(propBudget) {
    const startProps = this.propagations;
    const K = this.la2K ?? 24;
    const nbCap2 = this.la2NbCap ?? 24;
    const handleConfl = (confl) => {
      this.conflicts++;
      const { learnt, btLevel, lbd } = this.analyze(confl);
      this.cancelUntil(btLevel);
      if (learnt.length === 1) {
        if (!this.enqueue(learnt[0])) return 'unsat';
      } else {
        const noff = this.addClause(learnt, true);
        this.pool[noff + 2] = lbd;
        this.enqueue(learnt[0], noff);
      }
      const c2 = this.propagate();
      if (c2 !== -1 && this.trailLim.length === 0) return 'unsat';
      if (c2 !== -1) this.cancelUntil(0);
      return 'failed';
    };
    const probe1 = (l, list) => {
      const mark = this.trailLen;
      this.trailLim.push(mark);
      this.enqueue(l);
      const confl = this.propagate();
      if (confl !== -1) return handleConfl(confl);
      list.length = 0;
      for (let i = mark; i < this.trailLen; i++) list.push(this.trail[i]);
      this.cancelUntil(0);
      return list;
    };
    const probe2 = (l1, l2, list) => {
      const mark = this.trailLen;
      this.trailLim.push(mark);
      this.enqueue(l1);
      let confl = this.propagate();
      if (confl !== -1) return handleConfl(confl);
      this.trailLim.push(this.trailLen);
      this.enqueue(l2);
      confl = this.propagate();
      if (confl !== -1) return handleConfl(confl);
      list.length = 0;
      for (let i = mark; i < this.trailLen; i++) list.push(this.trail[i]);
      this.cancelUntil(0);
      return list;
    };
    const cands = (this.cellVarsArr || []).filter((v) => this.assigns[v] === UNDEF);
    cands.sort((a, b) => this.scoreOf(b) - this.scoreOf(a) || a - b);
    const setA = [], setB = [], s00 = [], s01 = [], s10 = [], s11 = [];
    for (const v of cands.slice(0, K)) {
      if (this.propagations - startProps > propBudget) break;
      if (this.assigns[v] !== UNDEF) continue;
      const A = probe1(lit(v, false), setA);
      if (A === 'unsat') return 'unsat';
      if (this.assigns[v] !== UNDEF) continue;
      const B = probe1(lit(v, true), setB);
      if (B === 'unsat') return 'unsat';
      if (A === 'failed' || B === 'failed') continue;
      // choose u: highest-activity cell var in symmetric difference
      const epA = ++this.pmEpoch;
      for (const y of A) this.pmMark[y] = epA;
      const epB = ++this.pmEpoch;
      for (const y of B) this.pmMark[y] = epB;
      let u = -1, uScore = -1;
      const consider = (y) => {
        const w = y >> 1;
        if (w === v || this.assigns[w] !== UNDEF) return;
        if (this.cellVarSet && !this.cellVarSet.has(w)) return;
        const sc = this.scoreOf(w);
        if (sc > uScore) { uScore = sc; u = w; }
      };
      for (const y of A) if (this.pmMark[y] !== epB) consider(y);
      for (const y of B) if (this.pmMark[y] !== epA) consider(y);
      if (u < 0) continue;
      const combos = [
        [lit(v, false), lit(u, false), s00],
        [lit(v, false), lit(u, true), s01],
        [lit(v, true), lit(u, false), s10],
        [lit(v, true), lit(u, true), s11],
      ];
      const okSets = [];
      let bad = false;
      for (const [l1, l2, lst] of combos) {
        if (this.propagations - startProps > propBudget) { bad = true; break; }
        const r = probe2(l1, l2, lst);
        if (r === 'unsat') return 'unsat';
        if (r !== 'failed') okSets.push(lst);
        else okSets.push(null);
      }
      if (bad) break;
      // 4-way intersection -> units
      const live = okSets.filter(Boolean);
      if (live.length === 4) {
        const inAll = [];
        const inS01 = new Set(s01);
        const inS10 = new Set(s10);
        const inS11 = new Set(s11);
        for (const y of s00) {
          const w = y >> 1;
          if (w === v || w === u) continue;
          if (inS01.has(y) && inS10.has(y) && inS11.has(y) && this.assigns[w] === UNDEF) inAll.push(y);
        }
        for (const y of inAll) this.enqueue(y);
        if (inAll.length) {
          const c = this.propagate();
          if (c !== -1) return 'unsat';
        }
        // pairwise (over u) common -> binary nogoods on v
        const addPair = (sA, sB, lv) => {
          const inB = new Set(sB);
          let nb = 0;
          for (const y of sA) {
            const w = y >> 1;
            if (w === v || w === u || nb >= nbCap2) continue;
            if (inB.has(y) && (this.nbAll || (this.cellVarSet && this.cellVarSet.has(w)))) {
              this.addClause([lv ^ 1, y], true); nb++;
            }
          }
        };
        addPair(s00, s01, lit(v, false));
        addPair(s10, s11, lit(v, true));
      }
    }
    return null;
  }
  // Vivification of learnt clauses at level 0 (sound shortening rules).
  vivifyClause(off) {
    const size = this.pool[off], base = off + 4;
    const C = Array.from(this.pool.subarray(base, base + size));
    let cut = C.length;
    const drop = new Set();
    let replaced = false;
    for (let k = 1; k < C.length; k++) {
      const l = C[k];
      const lv = this.litVal(l);
      if (lv === TRUE) { cut = k + 1; break; }
      if (lv === FALSE) { drop.add(k); continue; }
      this.trailLim.push(this.trailLen);
      this.enqueue(l ^ 1);
      const confl = this.propagate();
      if (confl !== -1) {
        this.conflicts++;
        const { learnt, btLevel, lbd } = this.analyze(confl);
        this.cancelUntil(btLevel);
        if (learnt.length === 1) {
          if (!this.enqueue(learnt[0])) return 'unsat';
        } else {
          const noff = this.addClause(learnt, true);
          this.pool[noff + 2] = lbd;
          this.enqueue(learnt[0], noff);
        }
        const c2 = this.propagate();
        if (c2 !== -1 && this.trailLim.length === 0) return 'unsat';
        replaced = true;
        break;
      }
      if (this.litVal(C[0]) === TRUE) { cut = k + 1; break; }
    }
    this.cancelUntil(0);
    if (replaced) {
      this.removeClause(off);
      return 'shortened';
    }
    const nc = [];
    for (let k = 0; k < cut; k++) if (!drop.has(k)) nc.push(C[k]);
    if (nc.length === 0) return 'unsat';
    if (nc.length === C.length) return null;
    if (nc.length === 1) {
      this.removeClause(off);
      this.enqueue(nc[0]);
      const c = this.propagate();
      if (c !== -1) return 'unsat';
      return 'shortened';
    }
    // keep C[0] watched first: move a non-false lit to position 1 if needed
    const noff = this.addClause(nc, true);
    this.pool[noff + 2] = this.pool[off + 2];
    this.removeClause(off);
    return 'shortened';
  }
  vivifyRound(propBudget) {
    this._deferHeap = true;
    try { return this._vivifyRoundInner(propBudget); }
    finally { this._deferHeap = false; this.heapRebuild(); }
  }
  _vivifyRoundInner(propBudget) {
    const startProps = this.propagations;
    const cand = this.learnts.filter((o) => this.pool[o + 2] <= 8 && this.pool[o] >= 3);
    cand.sort((a, b) => this.pool[b] - this.pool[a] || a - b);
    const alive = new Set(this.learnts);
    for (const off of cand) {
      if (this.propagations - startProps > propBudget) break;
      if (!alive.has(off)) continue;
      if (this.locked(off)) continue;
      const r = this.vivifyClause(off);
      if (r === 'unsat') return 'unsat';
    }
    return null;
  }
  // Lookahead probing at decision points: failed probes learn via analyze;
  // common implications become merge clauses (y, ¬decK..¬dec1); the best
  // product-score candidate is returned as the next decision.
  laProbe(M, propBudget) {
    const baseLevel = this.trailLim.length;
    const startProps = this.propagations;
    const cands = (this.cellVarsArr || []).filter((v) => this.assigns[v] === UNDEF);
    cands.sort((a, b) => this.scoreOf(b) - this.scoreOf(a) || a - b);
    const top = cands.slice(0, M);
    const decLits = [];
    for (let i = 0; i < baseLevel; i++) decLits.push(this.trail[this.trailLim[i]]);
    let bestLit = -1, bestScore = -1;
    const merges = [];
    const probeSide = (l, list) => {
      const mark = this.trailLen;
      this.trailLim.push(mark);
      this.enqueue(l);
      const confl = this.propagate();
      if (confl !== -1) {
        this.conflicts++;
        const { learnt, btLevel, lbd } = this.analyze(confl);
        this.cancelUntil(btLevel);
        if (learnt.length === 1) {
          if (!this.enqueue(learnt[0])) return { unsat: true };
        } else {
          const noff = this.addClause(learnt, true);
          this.pool[noff + 2] = lbd;
          this.enqueue(learnt[0], noff);
        }
        const c2 = this.propagate();
        if (c2 !== -1) {
          if (this.trailLim.length === 0) return { unsat: true };
          return { confl: c2 };
        }
        if (btLevel < baseLevel) return { abort: true };
        return { failed: true };
      }
      list.length = 0;
      for (let i = mark; i < this.trailLen; i++) list.push(this.trail[i]);
      this.cancelUntil(baseLevel);
      return { set: list };
    };
    for (const v of top) {
      if (this.propagations - startProps > propBudget) break;
      if (this.assigns[v] !== UNDEF) continue;
      const p = this.phase[v] === 1 ? (v << 1) : (v << 1) | 1;
      const r1 = probeSide(p, this.pmListA);
      if (r1.unsat) return { unsat: true };
      if (r1.confl !== undefined) return { confl: r1.confl };
      if (r1.abort) return { lit: -1 };
      if (r1.failed) continue;
      if (this.assigns[v] !== UNDEF) continue;
      const r2 = probeSide(p ^ 1, this.pmListB);
      if (r2.unsat) return { unsat: true };
      if (r2.confl !== undefined) return { confl: r2.confl };
      if (r2.abort) return { lit: -1 };
      if (r2.failed) continue;
      const epoch = ++this.pmEpoch;
      for (const y of r2.set) this.pmMark[y] = epoch;
      let added = 0;
      for (const y of r1.set) {
        if ((y >> 1) === v) continue;
        if (this.pmMark[y] === epoch && this.assigns[y >> 1] === UNDEF && added < this.laMergeCap) {
          merges.push(y); added++;
        }
      }
      const score = r1.set.length * r2.set.length;
      if (score > bestScore) {
        bestScore = score;
        bestLit = r1.set.length >= r2.set.length ? p : p ^ 1;
      }
    }
    for (const y of merges) {
      if (this.assigns[y >> 1] !== UNDEF) continue;
      if (decLits.length === 0) {
        this.enqueue(y);
      } else {
        const cl = [y];
        for (let i = decLits.length - 1; i >= 0; i--) cl.push(decLits[i] ^ 1);
        const off = this.addClause(cl, true);
        this.pool[off + 2] = baseLevel;
        this.enqueue(y, off);
      }
    }
    if (merges.length) {
      const c = this.propagate();
      if (c !== -1) {
        if (this.trailLim.length === 0) return { unsat: true };
        return { confl: c };
      }
    }
    return { lit: bestLit };
  }
  // search until solved or budgets exhausted. Returns 'sat'|'unsat'|'budget'.
  search(maxConflicts, opts = {}) {
    if (!this.ok) return 'unsat';
    const probe = !!opts.probe && !(opts.baseLevel > 0);
    const baseLevel = opts.baseLevel ?? 0;
    this._core = null;
    const probeEvery = opts.probeEvery || 8000;
    const probeK = opts.probeK || 200;
    const probeBudget = opts.probeBudget || 2000000;
    this.nbCap = opts.nbCap ?? 24;
    this.nbAll = !!opts.nbAll;
    this.la2 = !!opts.la2;
    this.la2Every = opts.la2Every ?? 30000;
    this.la2Budget = opts.la2Budget ?? 6000000;
    this.la2K = opts.la2K ?? 24;
    this.la2NbCap = opts.la2NbCap ?? 24;
    this.subsume = !!opts.subsume;
    this.subsEvery = opts.subsEvery ?? 20000;
    this.subsBudget = opts.subsBudget ?? 3000000;
    this.probeBump = !!opts.probeBump;
    this.minCap = opts.minCap ?? 1000000;
    this.minSteps = opts.minSteps ?? 1000000;
    this.laMergeCap = opts.mergeCap ?? 6;
    this.cellOnly = !!opts.cellOnly;
    this.bumpLearntOnly = !!opts.bumpLearntOnly;
    this.useTargetPhase = !!opts.targetPhase;
    if (this.useTargetPhase && !this.targetPhase) { this.targetPhase = new Int8Array(this.nVars); this.bestTrail = 0; this.targetSaved = false; }
    let ss = this._ss;
    if (!ss || ss.gluQ !== (opts.gluQ ?? 50)) {
      ss = this._ss = {
        nextProbe: probeEvery,
        nextVivify: opts.vivifyEvery || 8000,
        nextReduce: null,
        lastLa: -1000000,
        gluQ: opts.gluQ ?? 50,
        lbdQueue: new Int32Array(opts.gluQ ?? 50),
        lbdQHead: 0, lbdQSize: 0, lbdQSum: 0, lbdGlobalSum: 0, lbdGlobalN: 0,
      };
    }
    let nextProbe = ss.nextProbe;
    let nextLa2 = this.la2 ? this.la2Every : Infinity;
    let nextSubs = this.subsume ? this.subsEvery : Infinity;
    let nextVivify = ss.nextVivify;
    const runProbe = () => {
      let cands;
      if (opts.probeAll) {
        cands = [];
        for (let v = 0; v < this.nVars; v++) if (this.assigns[v] === UNDEF) cands.push(v);
      } else {
        cands = (this.cellVarsArr || []).filter((v) => this.assigns[v] === UNDEF);
      }
      cands.sort((a, b) => this.scoreOf(b) - this.scoreOf(a) || a - b);
      const r = this.probeRound(cands.slice(0, probeK), probeBudget);
      return r === 'unsat' ? 'unsat' : null;
    };
    if (probe && !this.searchStarted) {
      this.searchStarted = true;
      if (opts.probeDeep) {
        // iterated level-0 probing to fixpoint: repeat rounds while the
        // level-0 trail keeps growing (bounded by probeDeepBudget props).
        const deepBudget = opts.probeDeepBudget ?? 20000000;
        const deepK = opts.probeDeepK ?? probeK;
        const startP = this.propagations;
        let prevTrail = -1;
        while (this.trailLen !== prevTrail && this.propagations - startP < deepBudget) {
          prevTrail = this.trailLen;
          let cands;
          if (opts.probeAll) {
            cands = [];
            for (let v = 0; v < this.nVars; v++) if (this.assigns[v] === UNDEF) cands.push(v);
          } else {
            cands = (this.cellVarsArr || []).filter((v) => this.assigns[v] === UNDEF);
          }
          cands.sort((a, b) => this.scoreOf(b) - this.scoreOf(a) || a - b);
          const r = this.probeRound(cands.slice(0, deepK), Math.min(probeBudget, deepBudget - (this.propagations - startP)));
          if (r === 'unsat') return 'unsat';
          if (this.trailLen >= this.nVars) return 'sat';
        }
      } else {
        const r = runProbe();
        if (r) return r;
        if (this.trailLen >= this.nVars) return 'sat';
      }
    }
    let nextReduce = ss.nextReduce !== null ? ss.nextReduce : this.conflicts + (opts.reduceEvery || 2000);
    let pendingConfl = -1;
    let lastLa = ss.lastLa;
    const gluQ = opts.gluQ ?? 50, gluF = opts.gluF ?? 1.1;
    const lbdQueue = ss.lbdQueue;
    let lbdQHead = ss.lbdQHead, lbdQSize = ss.lbdQSize, lbdQSum = ss.lbdQSum, lbdGlobalSum = ss.lbdGlobalSum, lbdGlobalN = ss.lbdGlobalN;
    const saveSS = () => { ss.nextProbe = nextProbe; ss.nextVivify = nextVivify; ss.nextReduce = nextReduce; ss.lastLa = lastLa; ss.lbdQHead = lbdQHead; ss.lbdQSize = lbdQSize; ss.lbdQSum = lbdQSum; ss.lbdGlobalSum = lbdGlobalSum; ss.lbdGlobalN = lbdGlobalN; };
    const stallConf = opts.stallConf || 0, maxProps = opts.maxProps || 0;
    const decideOrder = opts.decideOrder || this.decideOrder || null;
    let doPtr = 0;
    const laProbeOn = !!opts.laProbe, laMaxLevel = opts.laMaxLevel ?? 16, laEvery = opts.laEvery ?? 40;
    const laM = opts.laM ?? 24, laBudget = opts.laBudget ?? 300000, laDecide = opts.laDecide !== false, laDecideMaxLevel = opts.laDecideMaxLevel ?? 999;
    const vivifyOn = !!opts.vivify, vivifyBudget = opts.vivifyBudget || 2000000, vivifyEvery = opts.vivifyEvery || 8000;
    const reduceEvery = opts.reduceEvery || 2000;
    for (;;) {
      const confl = pendingConfl !== -1 ? pendingConfl : this.propagate(); pendingConfl = -1;
      if (confl !== -1) {
        this.conflicts++;
        if (stallConf && this.conflicts > 8000 && this.conflicts - (this._lastProgConf || 0) > stallConf && this.maxTrail < 0.45 * this.nVars && this.lvl0Max < 8000) { saveSS(); return 'stall'; }
        if (this.trailLim.length === baseLevel) {
          if (baseLevel === 0) { saveSS(); return 'unsat'; }
          const { learnt } = this.analyze(confl);
          this._core = learnt.filter((l) => this.level[l >> 1] >= 1 && this.level[l >> 1] <= baseLevel).map((l) => l >> 1);
          saveSS(); return 'unsat';
        }
        const { learnt, btLevel, lbd } = this.analyze(confl);
        if (btLevel < baseLevel) {
          this._core = learnt.filter((l) => this.level[l >> 1] >= 1 && this.level[l >> 1] <= baseLevel).map((l) => l >> 1);
          saveSS(); return 'unsat';
        }
        this.cancelUntil(btLevel);
        if (learnt.length === 1) {
          if (!this.enqueue(learnt[0])) { saveSS(); return 'unsat'; }
        } else {
          const off = this.addClause(learnt, true);
          this.pool[off + 2] = lbd;
          this.enqueue(learnt[0], off);
        }
        this.varInc *= this.invVarDecay;
        this.claInc *= CLA_INV;
        if (lbdQSize === gluQ) lbdQSum -= lbdQueue[lbdQHead];
        else lbdQSize++;
        lbdQueue[lbdQHead] = lbd; lbdQSum += lbd; lbdQHead = (lbdQHead + 1) % gluQ;
        lbdGlobalSum += lbd; lbdGlobalN++;
        if (lbdQSize === gluQ && lbdQSum / gluQ > gluF * (lbdGlobalSum / lbdGlobalN) && this.trailLim.length > 0) {
          if (this.useTargetPhase && this.trailLen > this.bestTrail) {
            this.bestTrail = this.trailLen;
            for (let ti = 0; ti < this.trailLen; ti++) { const l = this.trail[ti]; this.targetPhase[l >> 1] = this.assigns[l >> 1] === TRUE ? 1 : 0; }
            this.targetSaved = true;
          }
          this.cancelUntil(baseLevel);
          lbdQSize = 0; lbdQSum = 0; lbdQHead = 0;
        }
        if (this.conflicts >= nextReduce) {
          this.reduceDB();
          nextReduce = this.conflicts + reduceEvery;
        }
        if (probe && this.conflicts >= nextProbe && this.trailLim.length === 0) {
          const r = runProbe();
          if (r) { saveSS(); return r; }
          nextProbe = this.conflicts + probeEvery;
          if (this.trailLen >= this.nVars) { saveSS(); return 'sat'; }
        }
        if (vivifyOn && baseLevel === 0 && this.conflicts >= nextVivify && this.trailLim.length === 0) {
          const r = this.vivifyRound(vivifyBudget);
          if (r === 'unsat') { saveSS(); return 'unsat'; }
          nextVivify = this.conflicts + vivifyEvery;
          if (this.trailLen >= this.nVars) { saveSS(); return 'sat'; }
        }
        if (this.la2 && baseLevel === 0 && this.conflicts >= nextLa2 && this.trailLim.length === 0) {
          const r2 = this.la2Round(this.la2Budget);
          if (r2 === 'unsat') { saveSS(); return 'unsat'; }
          const l0b = this.trailLim.length ? this.trailLim[0] : this.trailLen;
          if (l0b > this.lvl0Max) this.lvl0Max = l0b;
          nextLa2 = this.conflicts + this.la2Every;
          if (this.trailLen >= this.nVars) { saveSS(); return 'sat'; }
        }
        if (this.subsume && baseLevel === 0 && this.conflicts >= nextSubs && this.trailLim.length === 0) {
          const r3 = this.subsumeRound(this.subsBudget);
          if (r3 === 'unsat') { saveSS(); return 'unsat'; }
          nextSubs = this.conflicts + this.subsEvery;
          if (this.trailLen >= this.nVars) { saveSS(); return 'sat'; }
        }
        if (this.conflicts >= maxConflicts) { saveSS(); return 'budget'; }
        if (maxProps && this.propagations >= maxProps) { saveSS(); return 'budget'; }
      } else {
        if (this.trailLen > this.maxTrail) { this.maxTrail = this.trailLen; this._lastProgConf = this.conflicts; }
        const l0 = this.trailLim.length ? this.trailLim[0] : this.trailLen;
        if (l0 > this.lvl0Max) { this.lvl0Max = l0; this._lastProgConf = this.conflicts; }
        let decLit = -1;
        if (laProbeOn && this.trailLim.length <= laMaxLevel && this.decisions - lastLa >= laEvery) {
          lastLa = this.decisions;
          const r = this.laProbe(laM, laBudget);
          if (r.unsat) { saveSS(); return 'unsat'; }
          if (r.confl !== undefined) { pendingConfl = r.confl; continue; }
          if (r.lit !== -1 && laDecide && this.trailLim.length <= laDecideMaxLevel && this.assigns[r.lit >> 1] === UNDEF) decLit = r.lit;
          if (this.conflicts >= maxConflicts) { saveSS(); return 'budget'; }
          if (maxProps && this.propagations >= maxProps) { saveSS(); return 'budget'; }
        }
        if (decLit !== -1) {
          this.decisions++;
          this.trailLim.push(this.trailLen);
          this.assigns[decLit >> 1] = (decLit & 1) === 1 ? 2 : 1;
          this.level[decLit >> 1] = this.trailLim.length;
          this.reason[decLit >> 1] = -1;
          this.trail[this.trailLen++] = decLit;
          continue;
        }
        let v = -1;
        if (decideOrder) {
          if (this.trailLim.length === 0) doPtr = 0;
          while (doPtr < decideOrder.length && this.assigns[decideOrder[doPtr]] !== UNDEF) doPtr++;
          if (doPtr < decideOrder.length) v = decideOrder[doPtr];
        }
        if (v === -1) v = this.pickVar();
        if (v === -1) {
          if (this.trailLen >= this.nVars) { saveSS(); return 'sat'; }
          for (let i = 0; i < this.nVars; i++) if (this.assigns[i] === UNDEF) { v = i; break; }
          if (v === -1) { saveSS(); return 'sat'; }
        }
        this.decisions++;
        this.trailLim.push(this.trailLen);
        const ph = (this.useTargetPhase && this.targetSaved) ? this.targetPhase[v] : this.phase[v];
        this.assigns[v] = ph === 1 ? 1 : 2;
        this.level[v] = this.trailLim.length;
        this.reason[v] = -1;
        this.trail[this.trailLen++] = lit(v, ph !== 1);
      }
    }
  }
}

const cnfCache = new WeakMap();
function encodeCached(P, enc) {
  const key = enc || '';
  let m = cnfCache.get(P);
  if (!m) { m = new Map(); cnfCache.set(P, m); }
  let e = m.get(key);
  if (e) return e;
  const { cnf, cellVar } = buildCNF(P, enc);
  cnf.data = cnf.data.subarray(0, cnf.len);
  const basePhase = new Int8Array(cnf.nVars);
  const rm = [], cm = [];
  for (let y = 0; y < P.H; y++) rm.push(lineMarginals(P.W, P.rows[y]));
  for (let x = 0; x < P.W; x++) cm.push(lineMarginals(P.H, P.cols[x]));
  for (let y = 0; y < P.H; y++) for (let x = 0; x < P.W; x++) {
    basePhase[cellVar[y * P.W + x]] = (rm[y][x] + cm[x][y]) >= 1 ? 1 : 0;
  }
  const rowCnt = P.rows.map((c) => countPlacements(P.W, c));
  const colCnt = P.cols.map((c) => countPlacements(P.H, c));
  const tight = new Float64Array(P.W * P.H);
  for (let y = 0; y < P.H; y++) for (let x = 0; x < P.W; x++) tight[y * P.W + x] = Math.min(rowCnt[y], colCnt[x]);
  const probeOrder = Array.from(cellVar).sort((a, b) => tight[a] - tight[b] || a - b);
  e = { cnf, cellVar, basePhase, probeOrder, rm, cm };
  m.set(key, e);
  return e;
}
function evictCNF(P) {
  const m = cnfCache.get(P);
  if (m) { for (const e of m.values()) { try { e.cnf.data.buffer.transfer(0); } catch {} } cnfCache.delete(P); }
}
function makeCDCLFor(P, opts = {}) {
  const { cnf, cellVar, basePhase, probeOrder, rm, cm } = encodeCached(P, opts.enc);
  const initPhase = Int8Array.from(basePhase);
  if (opts.phaseFlip) {
    for (let i = 0; i < P.W * P.H; i++) initPhase[cellVar[i]] ^= 1;
  }
  if (opts.phaseHash !== undefined) {
    // deterministic pseudo-random phases from a seed (portfolio diversity)
    let s = (opts.phaseHash * 2654435761) >>> 0;
    for (let i = 0; i < P.W * P.H; i++) {
      s = (s * 1664525 + 1013904223) >>> 0;
      initPhase[cellVar[i]] = (s >>> 31) & 1;
    }
  }
  if (opts.phaseMarginal !== undefined) {
    // marginal-threshold phases: filled iff rm+cm >= t (t=1 is default)
    const t = opts.phaseMarginal;
    for (let y = 0; y < P.H; y++) for (let x = 0; x < P.W; x++) {
      initPhase[cellVar[y * P.W + x]] = (rm[y][x] + cm[x][y]) >= t ? 1 : 0;
    }
  }
  if (opts.phaseVars) initPhase.set(opts.phaseVars);
  const cdOpts = { initPhase, cellVars: cellVar, probeOrder, keepLbd: opts.keepLbd, chb: opts.chb, varDecay: opts.varDecay, actSeed: opts.actSeed, targetPhase: opts.targetPhase };
  const cd = new CDCL(cnf, cdOpts);
  if (opts.bpMarg) {
    const marg = opts.bpMarg;
    for (let i = 0; i < P.W * P.H; i++) cd.phase[cellVar[i]] = marg[i] >= 0.5 ? 1 : 0;
    if (opts.bpOrder) {
      const cells = [];
      for (let i = 0; i < P.W * P.H; i++) if (Math.abs(marg[i] - 0.5) < 0.45) cells.push(i);
      cells.sort((a, b) => Math.abs(marg[a] - 0.5) - Math.abs(marg[b] - 0.5) || a - b);
      cd.decideOrder = Int32Array.from(cells.map((i) => cellVar[i]));
    }
    if (opts.bpAct) {
      for (let i = 0; i < P.W * P.H; i++) {
        const p = Math.abs(marg[i] - 0.5) * 2;
        cd.activity[cellVar[i]] = (opts.bpAct === 'pol' ? p : 1 - p) * 10;
      }
      for (let i = (cd.nVars >> 1) - 1; i >= 0; i--) cd.heapDown(i);
    }
  }
  return { cd, cellVar };
}

const CFG = {
  A: { probe: true },
  N: { probe: true, laProbe: true, laDecide: false },
  L4: { probe: true, laProbe: true, laDecideMaxLevel: 4, keepLbd: 4 },
  B: { probe: true, laProbe: true },
  C: { probe: true, probeEvery: 4000, reduceEvery: 4000, keepLbd: 4 },
  D: { probe: true, laProbe: true, vivify: true },
};
const PROP_BUDGET = K('propBudget', 210000000);
const PER_BIG_PROPS = K('perBigProps', 115000000);
const V1_TOTAL_BUDGET = 2200000;

function gridFromCD(cd, cellVar, P) {
  const grid = new Int8Array(P.W * P.H);
  for (let i = 0; i < P.W * P.H; i++) grid[i] = cd.assigns[cellVar[i]] === 1 ? 1 : 2;
  return grid;
}
function newPool() { return { data: new Int32Array(1 << 16), len: 0, count: 0, keys: new Set() }; }

// Portfolio v7: exact-continuation checkpoints. A-probe (1500c dpc, 4500c
// biteA) on every big; A-band bigs keep the probe instance as their attempt
// instance (probeBudget 800k is non-binding, trajectory identical to a fresh
// A attempt). N/L4 bigs get a fresh cfg instance checkpointed at 4500c.
// Order by score = biteA + 30000*mtFrac; mains continue in place with
// reserve-based caps. Attempts 2+ (config switches) run fresh with pool
// import in the redistribution phases.
// ---- Belief propagation + assumption-core repair for big puzzles ----
// BP over the cell/line factor graph: line factors compute exact weighted
// marginals via automaton forward-backward DP (per-position normalized).
// Polarized cells become CDCL assumptions; unsat cores identify wrongly
// polarized cells, which are dropped and the solve retried.
const _bpAlpha = new Float64Array(71 * 2600);
const _bpBeta = new Float64Array(71 * 2600);
function bpLineMarginals(clue, w, out) {
  const n = w.length, k = clue.length;
  const maxB = k ? Math.max(...clue) : 0;
  const S = (k + 1) * (maxB + 1);
  const alpha = _bpAlpha, beta = _bpBeta;
  alpha.fill(0, 0, (n + 1) * S); beta.fill(0, 0, (n + 1) * S);
  alpha[0] = 1;
  for (let i = 0; i < n; i++) {
    const w1 = w[i], w0 = 1 - w1;
    const base = i * S, nb = (i + 1) * S;
    let sum = 0;
    for (let j = 0; j <= k; j++) {
      const jb = j * (maxB + 1);
      for (let r = 0; r <= maxB; r++) {
        const a = alpha[base + jb + r];
        if (a === 0) continue;
        if (r === 0) alpha[nb + jb] += a * w0;
        else if (j < k && r === clue[j]) alpha[nb + jb + (maxB + 1)] += a * w0;
        if (j < k && r < clue[j]) alpha[nb + jb + r + 1] += a * w1;
      }
    }
    for (let s = 0; s < S; s++) sum += alpha[nb + s];
    if (sum <= 0) return false;
    const inv = 1 / sum;
    for (let s = 0; s < S; s++) alpha[nb + s] *= inv;
  }
  const nb = n * S;
  let bsum = 0;
  for (let j = 0; j <= k; j++) {
    const jb = j * (maxB + 1);
    for (let r = 0; r <= maxB; r++) {
      if ((j === k && r === 0) || (k > 0 && j === k - 1 && r === clue[k - 1])) { beta[nb + jb + r] = 1; bsum++; }
    }
  }
  if (!bsum) return false;
  for (let i = n - 1; i >= 0; i--) {
    const w1 = w[i], w0 = 1 - w1;
    const base = i * S, nb2 = (i + 1) * S;
    let sum = 0;
    for (let j = 0; j <= k; j++) {
      const jb = j * (maxB + 1);
      for (let r = 0; r <= maxB; r++) {
        let b = 0;
        if (r === 0) b += w0 * beta[nb2 + jb];
        else if (j < k && r === clue[j]) b += w0 * beta[nb2 + jb + (maxB + 1)];
        if (j < k && r < clue[j]) b += w1 * beta[nb2 + jb + r + 1];
        beta[base + jb + r] = b;
        sum += b;
      }
    }
    if (sum <= 0) return false;
    const inv = 1 / sum;
    for (let s = 0; s < S; s++) beta[base + s] *= inv;
  }
  for (let i = 0; i < n; i++) {
    const w1 = w[i], w0 = 1 - w1;
    const base = i * S, nb2 = (i + 1) * S;
    let num1 = 0, num0 = 0;
    for (let j = 0; j <= k; j++) {
      const jb = j * (maxB + 1);
      for (let r = 0; r <= maxB; r++) {
        const a = alpha[base + jb + r];
        if (a === 0) continue;
        if (j < k && r < clue[j]) num1 += a * w1 * beta[nb2 + jb + r + 1];
        if (r === 0) num0 += a * w0 * beta[nb2 + jb];
        else if (j < k && r === clue[j]) num0 += a * w0 * beta[nb2 + jb + (maxB + 1)];
      }
    }
    const tot = num1 + num0;
    out[i] = tot > 0 ? num1 / tot : 0.5;
  }
  return true;
}
function bpMarginals(P, opsBudget, roundsOpt, dampOpt, orderOpt, fixed, reinfOpt) {
  const W = P.W, H = P.H, N = W * H;
  const msgR = new Float64Array(N).fill(0.5), msgC = new Float64Array(N).fill(0.5);
  const w = new Float64Array(70), m = new Float64Array(70);
  const reinf = reinfOpt || 0;
  const bias = reinf ? new Float64Array(N) : null;
  let ops = 0;
  const lineOps = (clue, n) => n * (clue.length + 1) * 4;
  const rounds = roundsOpt !== undefined ? roundsOpt : K('bpRounds', 60);
  const damp = dampOpt !== undefined ? dampOpt : K('bpDamp', 0.3);
  const order = orderOpt || 0;
  for (let round = 0; round < rounds; round++) {
    let maxDelta = 0;
    for (let lix = 0; lix < H + W; lix++) {
      const li = order === 1 ? (H + W - 1 - lix) : order === 2 ? (lix < W ? H + lix : lix - W) : lix;
      const isRow = li < H;
      const clue = isRow ? P.rows[li] : P.cols[li - H];
      const n = isRow ? W : H;
      ops += lineOps(clue, n);
      if (ops > opsBudget) break;
      for (let i = 0; i < n; i++) {
        const c = isRow ? li * W + i : i * W + (li - H);
        if (fixed && fixed[c] >= 0) { w[i] = fixed[c] ? 1 - 1e-9 : 1e-9; continue; }
        let v = isRow ? msgC[c] : msgR[c];
        if (bias && bias[c] !== 0) {
          const odds = (v / (1 - v)) * Math.exp(bias[c]);
          v = odds / (1 + odds);
        }
        w[i] = v < 1e-9 ? 1e-9 : v > 1 - 1e-9 ? 1 - 1e-9 : v;
      }
      if (!bpLineMarginals(clue, w.subarray(0, n), m)) return null;
      for (let i = 0; i < n; i++) {
        const c = isRow ? li * W + i : i * W + (li - H);
        if (fixed && fixed[c] >= 0) continue;
        const a1 = m[i] / w[i], a0 = (1 - m[i]) / (1 - w[i]);
        const cav = a1 / (a1 + a0);
        const tgt = isRow ? msgR : msgC;
        const nv = tgt[c] * damp + cav * (1 - damp);
        const d = Math.abs(nv - tgt[c]);
        if (d > maxDelta) maxDelta = d;
        tgt[c] = nv < 1e-9 ? 1e-9 : nv > 1 - 1e-9 ? 1 - 1e-9 : nv;
      }
    }
    if (bias) {
      for (let i = 0; i < N; i++) {
        if (fixed && fixed[i] >= 0) continue;
        const a = msgR[i] * msgC[i], b = (1 - msgR[i]) * (1 - msgC[i]);
        const mi = a / (a + b);
        bias[i] += reinf * (2 * mi - 1);
        if (bias[i] > 12) bias[i] = 12; else if (bias[i] < -12) bias[i] = -12;
      }
    }
    if ((maxDelta < 1e-7 && !bias) || ops > opsBudget) break;
  }
  const marg = new Float64Array(N);
  for (let i = 0; i < N; i++) {
    if (fixed && fixed[i] >= 0) { marg[i] = fixed[i]; continue; }
    const a = msgR[i] * msgC[i], b = (1 - msgR[i]) * (1 - msgC[i]);
    marg[i] = a / (a + b);
  }
  return { marg, ops };
}
function bpExpandCore(cd, learntLits, assumpVarSet, varToCell) {
  const core = new Set();
  const seen = new Set();
  const stack = learntLits.map((l) => l >> 1);
  while (stack.length) {
    const v = stack.pop();
    if (seen.has(v)) continue;
    seen.add(v);
    if (assumpVarSet.has(v)) { core.add(varToCell[v]); continue; }
    if (cd.level[v] === 0) continue;
    const r = cd.reason[v];
    if (r >= 0) {
      const size = cd.pool[r], base = r + 4;
      for (let i = 0; i < size; i++) stack.push(cd.pool[base + i] >> 1);
    } else if (r < -1) {
      stack.push(((-r - 2) >> 1) >> 1);
    }
  }
  return [...core];
}
// Clone a pristine CDCL (post-construction state) via memcpy of its arenas:
// far cheaper than rebuilding watch lists per repair iteration.
function cloneCDCL(t) {
  const cd = Object.create(CDCL.prototype);
  const cp = (Ctor, a) => { if (!a) return null; const v = allocTyped(Ctor, a.length); v.set(a); return v; };
  cd.nVars = t.nVars;
  cd.assigns = cp(Int8Array, t.assigns); cd.level = cp(Int32Array, t.level); cd.reason = cp(Int32Array, t.reason);
  cd.phase = cp(Int8Array, t.phase); cd.activity = cp(Float64Array, t.activity); cd.seen = cp(Uint8Array, t.seen);
  cd.trail = cp(Int32Array, t.trail); cd.trailLen = t.trailLen; cd.trailLim = []; cd.qhead = t.qhead;
  cd.ok = t.ok; cd.conflicts = 0; cd.decisions = 0; cd.propagations = 0; cd.maxTrail = 0; cd.lvl0Max = 0;
  cd.varInc = 1; cd.claInc = 1; cd.varDecay = t.varDecay; cd.invVarDecay = t.invVarDecay; cd.keepLbd = t.keepLbd;
  cd.chb = t.chb; cd.chbAlpha = t.chbAlpha; cd.chbScore = cp(Float64Array, t.chbScore); cd.chbLast = cp(Int32Array, t.chbLast);
  cd.cellVarsArr = t.cellVarsArr; cd.cellVarSet = t.cellVarSet; cd.probeRank = cp(Int32Array, t.probeRank);
  cd.pool = cp(Int32Array, t.pool); cd.poolF = new Float32Array(cd.pool.buffer); cd.poolLen = t.poolLen; cd.learnts = [];
  cd.wArena = cp(Int32Array, t.wArena); cd.wArenaLen = t.wArenaLen; cd.wOff = cp(Int32Array, t.wOff); cd.wLen = cp(Int32Array, t.wLen); cd.wCap = cp(Int32Array, t.wCap);
  cd.iArena = cp(Int32Array, t.iArena); cd.iArenaLen = t.iArenaLen; cd.iOff = cp(Int32Array, t.iOff); cd.iLen = cp(Int32Array, t.iLen); cd.iCap = cp(Int32Array, t.iCap);
  cd.heap = cp(Int32Array, t.heap); cd.heapPos = cp(Int32Array, t.heapPos); cd.heapSize = t.heapSize;
  cd.lastProbe = cp(Int32Array, t.lastProbe); cd.searchStarted = false;
  cd.pmMark = cp(Int32Array, t.pmMark); cd.pmEpoch = 0; cd.pmListA = []; cd.pmListB = [];
  cd._ss = null; cd._core = null; cd._deferHeap = false; cd._lastProgConf = 0; cd._conflQ = -1;
  cd.useTargetPhase = false; cd.targetPhase = null; cd.bestTrail = 0; cd.targetSaved = false;
  cd.nbCap = 24; cd.nbAll = false; cd.la2 = false; cd.subsume = false; cd.probeBump = false;
  cd.minCap = 1000000; cd.minSteps = 1000000; cd.laMergeCap = 6; cd.cellOnly = false; cd.bumpLearntOnly = false;
  return cd;
}
function solveBigBPAttempt(P, bp, propCap, resume, cfgName) {
  if (!bp) return { grid: null, props: 0, ops: 0 };
  const marg = bp.marg;
  const N = P.W * P.H;
  const pol = (i) => Math.abs(marg[i] - 0.5);
  const cfg = { ...(CFG[cfgName] || CFG.N) };
  const tauBands = K('bpTauBands', [0.495, 0.45, 0.4, 0.35, 0.3]);
  let band = resume ? resume.band : 0;
  const dropped = resume ? resume.dropped : new Set();
  const flipped = resume ? resume.flipped : new Set();
  const assumpVal = resume ? resume.assumpVal : new Int8Array(N);
  if (!resume) for (let i = 0; i < N; i++) assumpVal[i] = bp.assump ? bp.assump[i] : (marg[i] >= 0.5 ? 1 : 0);
  let totProps = 0;
  let lastCoreSize = resume ? resume.lastCoreSize : 0;
  const tmpl = makeCDCLFor(P, cfg);
  const cellVar = tmpl.cellVar;
  if (K('bpActSeed', 0)) {
    const mode = K('bpActSeed', 0);
    for (let i = 0; i < N; i++) {
      const p = pol(i) * 2;
      tmpl.cd.activity[cellVar[i]] = (mode === 'pol' ? p : 1 - p) * 10;
    }
    for (let i = (tmpl.cd.nVars >> 1) - 1; i >= 0; i--) tmpl.cd.heapDown(i);
  }
  for (let iter = 0; iter < K('bpMaxIter', 150); iter++) {
    if (totProps >= propCap) break;
    const units = [];
    for (let i = 0; i < N; i++) if (pol(i) >= tauBands[band] && !dropped.has(i)) units.push(i);
    const cd = cloneCDCL(tmpl.cd);
    for (let i = 0; i < N; i++) cd.phase[cellVar[i]] = assumpVal[i];
    let confl = false;
    for (const i of units) if (!cd.enqueue((cellVar[i] << 1) | (assumpVal[i] === 1 ? 0 : 1))) confl = true;
    if (!confl && cd.propagate() !== -1) confl = true;
    let r = 'unsat';
    if (!confl) r = cd.search(2000000, { ...cfg, maxProps: Math.min(K('bpIterCap', 4000000), propCap - totProps) });
    totProps += cd.propagations;
    if (r === 'sat') {
      const grid = gridFromCD(cd, cellVar, P);
      cd.dispose(); tmpl.cd.dispose();
      return { grid: verifyGrid(P, grid) ? grid : null, props: totProps, ops: bp.ops };
    }
    cd.dispose();
    if (K('bpDebug', 0)) console.log(`    iter${iter} band=${band} units=${units.length} r=${r} tot=${(totProps / 1e6).toFixed(2)}M dropped=${dropped.size} flipped=${flipped.size}`);
    if (r === 'budget') {
      if (band < tauBands.length - 1) { band++; continue; }
      break;
    }
    // unsat: extract core via an assumption run over the same unit set
    const cd2 = cloneCDCL(tmpl.cd), cellVar2 = cellVar;
    for (let i = 0; i < N; i++) cd2.phase[cellVar2[i]] = assumpVal[i];
    const varToCell = new Int32Array(cd2.nVars).fill(-1);
    for (let i = 0; i < N; i++) varToCell[cellVar2[i]] = i;
    const assumpVarSet = new Set(units.map((i) => cellVar2[i]));
    let learntLits = null;
    for (const i of units) {
      cd2.trailLim.push(cd2.trailLen);
      const l = (cellVar2[i] << 1) | (assumpVal[i] === 1 ? 0 : 1);
      if (!cd2.enqueue(l)) { learntLits = [l ^ 1]; break; }
      const c = cd2.propagate();
      if (c !== -1) { learntLits = cd2.analyze(c).learnt; break; }
    }
    if (!learntLits) {
      const r2 = cd2.search(2000000, { ...cfg, maxProps: Math.min(K('bpIterCap', 4000000), propCap - totProps), baseLevel: units.length });
      if (r2 === 'sat') {
        const grid = gridFromCD(cd2, cellVar2, P);
        totProps += cd2.propagations;
        cd2.dispose(); tmpl.cd.dispose();
        return { grid: verifyGrid(P, grid) ? grid : null, props: totProps, ops: bp.ops };
      }
      if (r2 === 'unsat' && cd2._core) learntLits = cd2._core.map((v) => v << 1);
    }
    totProps += cd2.propagations;
    const core = learntLits ? bpExpandCore(cd2, learntLits, assumpVarSet, varToCell) : [];
    cd2.dispose();
    if (!core.length) break;
    lastCoreSize = core.length;
    core.sort((a, b) => pol(a) - pol(b) || a - b);
    const dropN = K('bpDropN', 0) > 0 ? Math.min(K('bpDropN', 0), core.length) : Math.max(1, Math.ceil(core.length * K('bpDropFrac', 0.5)));
    for (let i = 0; i < dropN; i++) {
      const ci = core[i];
      if (K('bpFlip', 0) && !flipped.has(ci)) { flipped.add(ci); assumpVal[ci] ^= 1; }
      else dropped.add(ci);
    }
  }
  tmpl.cd.dispose();
  let uncertain = 0;
  for (let i = 0; i < N; i++) if (pol(i) < 0.4) uncertain++;
  return { grid: null, props: totProps, ops: bp.ops, state: { marg, band, dropped, flipped, assumpVal, lastCoreSize, uncertain, assump: bp.assump } };
}
function bpDecimate(P, rounds, damp, order, stages) {
  const N = P.W * P.H;
  const fixed = new Int8Array(N).fill(-1);
  let marg = null, ops = 0, fixedCount = 0;
  for (let stage = 0; stage < stages; stage++) {
    const bp = bpMarginals(P, K('bpOpsBudget', 500000000), rounds, damp, order, fixed);
    if (!bp) return null;
    marg = bp.marg; ops += bp.ops;
    const cand = [];
    for (let i = 0; i < N; i++) if (fixed[i] < 0) cand.push(i);
    cand.sort((a, b) => Math.abs(marg[b] - 0.5) - Math.abs(marg[a] - 0.5) || a - b);
    const nFix = stage === stages - 1 ? cand.length : Math.max(1, Math.floor(cand.length * K('bpDecimFrac', 0.25)));
    for (let q = 0; q < nFix; q++) { const i = cand[q]; fixed[i] = marg[i] >= 0.5 ? 1 : 0; fixedCount++; }
    if (fixedCount >= N) break;
  }
  const assump = new Int8Array(N);
  for (let i = 0; i < N; i++) assump[i] = fixed[i] >= 0 ? fixed[i] : (marg[i] >= 0.5 ? 1 : 0);
  return { marg, ops, assump };
}
function solveBigBP(P, propCap, resume) {
  const variants = K('bpVariants', [[60, 0.3, 0], [100, 0.3, 0], [40, 0.3, 1], [150, 0.15, 0], [80, 0.5, 2]]);
  const variantStates = resume && resume.variantStates ? resume.variantStates : [];
  let totProps = 0, totOps = 0;
  let uncertain = resume ? resume.uncertain : 0, lastCoreSize = resume ? resume.lastCoreSize : 0;
  for (let vi = 0; vi < variants.length; vi++) {
    if (totProps >= propCap) break;
    if (totOps > K('bpSolveOpsCap', 120000000)) break;
    const v = variants[vi];
    const st = variantStates[vi];
    const bp = st && st.marg ? { marg: st.marg, ops: 0, assump: st.assump } : (v[4] ? bpDecimate(P, v[0], v[1], v[2], v[4]) : bpMarginals(P, K('bpOpsBudget', 500000000), v[0], v[1], v[2]));
    if (!bp) continue;
    totOps += bp.ops || 0;
    const cap = Math.min(K('bpVariantCap', 12000000), propCap - totProps);
    if (cap < 500000) break;
    const res = solveBigBPAttempt(P, bp, cap, st, v[3]);
    totProps += res.props; totOps += res.ops;
    if (res.grid) return { grid: res.grid, props: totProps, ops: totOps };
    if (res.state) {
      variantStates[vi] = res.state;
      if (vi === 0) { uncertain = res.state.uncertain; lastCoreSize = res.state.lastCoreSize; }
    }
  }
  return { grid: null, props: totProps, ops: totOps, state: { variantStates, uncertain, lastCoreSize } };
}
// ---- round-8 merge: BP decimation + BP-guided DFS levers (from the parallel
// round-7 candidate, builder bf513fd0; proven to crack set3 i010 + set6 i009) ----
// Fixed-aware BP with warm start for decimation rounds.
function bpMarginals2(P, fixed, damp, rounds, opsBudget, init) {
  const W = P.W, H = P.H, N = W * H;
  const msgR = init ? Float64Array.from(init.msgR) : new Float64Array(N).fill(0.5);
  const msgC = init ? Float64Array.from(init.msgC) : new Float64Array(N).fill(0.5);
  for (let i = 0; i < N; i++) if (fixed[i] >= 0) { msgR[i] = fixed[i]; msgC[i] = fixed[i]; }
  const w = new Float64Array(70), m = new Float64Array(70);
  let ops = 0;
  const lineOps = (clue, n) => n * (clue.length + 1) * 4;
  for (let round = 0; round < rounds; round++) {
    let maxDelta = 0;
    for (let li = 0; li < H + W; li++) {
      const isRow = li < H;
      const clue = isRow ? P.rows[li] : P.cols[li - H];
      const n = isRow ? W : H;
      ops += lineOps(clue, n);
      if (ops > opsBudget) break;
      for (let i = 0; i < n; i++) {
        const c = isRow ? li * W + i : i * W + (li - H);
        const v = isRow ? msgC[c] : msgR[c];
        w[i] = v < 1e-9 ? 1e-9 : v > 1 - 1e-9 ? 1 - 1e-9 : v;
      }
      if (!bpLineMarginals(clue, w.subarray(0, n), m)) return null;
      for (let i = 0; i < n; i++) {
        const c = isRow ? li * W + i : i * W + (li - H);
        if (fixed[c] >= 0) continue;
        const a1 = m[i] / w[i], a0 = (1 - m[i]) / (1 - w[i]);
        const cav = a1 / (a1 + a0);
        const tgt = isRow ? msgR : msgC;
        const nv = tgt[c] * damp + cav * (1 - damp);
        const d = Math.abs(nv - tgt[c]);
        if (d > maxDelta) maxDelta = d;
        tgt[c] = nv < 1e-9 ? 1e-9 : nv > 1 - 1e-9 ? 1 - 1e-9 : nv;
      }
    }
    if (maxDelta < 1e-7 || ops > opsBudget) break;
  }
  const marg = new Float64Array(N);
  for (let i = 0; i < N; i++) {
    if (fixed[i] >= 0) { marg[i] = fixed[i]; continue; }
    const a = msgR[i] * msgC[i], b = (1 - msgR[i]) * (1 - msgC[i]);
    marg[i] = a / (a + b);
  }
  return { marg, ops, msgR, msgC };
}
// BP decimation: repeatedly fix the most polarized batch of cells, re-run BP
// warm-started; once >=55% fixed, hand the fixed set to CDCL. On BP/CDCL
// contradiction, unfix the least-polarized quarter of fixed cells and ban them.
function solveBigBPDec(P, propCap, damp, opsCap = 150000000) {
  const N = P.W * P.H;
  const fixed = new Int8Array(N).fill(-1);
  const fixPol = new Float64Array(N);
  const banned = new Set();
  let totProps = 0, totOps = 0, lastMarg = null;
  let backtracks = 0;
  const cfg = { ...CFG.N };
  let tmpl = null;
  const finish = (grid) => {
    if (tmpl) tmpl.cd.dispose();
    return { grid: grid && verifyGrid(P, grid) ? grid : null, props: totProps, ops: totOps, marg: lastMarg };
  };
  for (let round = 0; round < 40; round++) {
    if (totOps > opsCap) break;
    const bp = bpMarginals2(P, fixed, damp, 40, Math.max(1000000, opsCap - totOps));
    if (!bp) {
      if (++backtracks > 24) break;
      let worst = -1, worstPol = 2;
      for (let i = 0; i < N; i++) if (fixed[i] >= 0 && fixPol[i] < worstPol) { worstPol = fixPol[i]; worst = i; }
      if (worst < 0) break;
      fixed[worst] = -1;
      banned.add(worst);
      continue;
    }
    totOps += bp.ops;
    lastMarg = bp.marg;
    const marg = bp.marg;
    let nFixed = 0;
    for (let i = 0; i < N; i++) if (fixed[i] >= 0) nFixed++;
    if (nFixed >= N * 0.55 && totProps < propCap) {
      if (!tmpl) tmpl = makeCDCLFor(P, cfg);
      const cellVar = tmpl.cellVar;
      const cd = cloneCDCL(tmpl.cd);
      for (let i = 0; i < N; i++) cd.phase[cellVar[i]] = marg[i] >= 0.5 ? 1 : 0;
      let confl = false;
      for (let i = 0; i < N; i++) if (fixed[i] >= 0) {
        if (!cd.enqueue((cellVar[i] << 1) | (fixed[i] === 1 ? 0 : 1))) confl = true;
      }
      if (!confl && cd.propagate() !== -1) confl = true;
      let r = 'unsat';
      if (!confl) r = cd.search(400000, { ...cfg, maxProps: Math.min(3000000, propCap - totProps) });
      totProps += cd.propagations;
      if (r === 'sat') {
        const grid = gridFromCD(cd, cellVar, P);
        cd.dispose();
        return finish(grid);
      }
      cd.dispose();
      if (r === 'unsat') {
        if (++backtracks > 24) break;
        const fx = [];
        for (let i = 0; i < N; i++) if (fixed[i] >= 0) fx.push(i);
        fx.sort((a, b) => fixPol[a] - fixPol[b] || a - b);
        const dropN = Math.max(1, Math.ceil(fx.length / 4));
        for (let i = 0; i < dropN; i++) { fixed[fx[i]] = -1; banned.add(fx[i]); }
        continue;
      }
    }
    if (nFixed >= N) {
      const grid = new Int8Array(N);
      for (let i = 0; i < N; i++) grid[i] = fixed[i] === 1 ? 1 : 2;
      return finish(grid);
    }
    const free = [];
    for (let i = 0; i < N; i++) if (fixed[i] < 0 && !banned.has(i)) free.push(i);
    if (!free.length) break;
    free.sort((a, b) => Math.abs(marg[b] - 0.5) - Math.abs(marg[a] - 0.5) || a - b);
    let batch = free.filter((i) => Math.abs(marg[i] - 0.5) >= 0.49);
    const minBatch = Math.max(8, Math.floor(free.length * 0.04));
    if (batch.length < minBatch) batch = free.slice(0, minBatch);
    if (batch.length > Math.max(64, Math.floor(free.length * 0.35))) batch = batch.slice(0, Math.max(64, Math.floor(free.length * 0.35)));
    for (const i of batch) { fixed[i] = marg[i] >= 0.5 ? 1 : 0; fixPol[i] = Math.abs(marg[i] - 0.5); }
  }
  return finish(null);
}
// BP-guided DFS over the v1 line engine: probe + strong branching ordered by
// BP marginals, with warm BP refresh every 12 depth levels.
function solveBigBPDFS(P, workBudget, initMarg) {
  const N = P.W * P.H;
  let marg = initMarg || null, totOps = 0;
  if (!marg) {
    const bp = bpMarginals(P, K('bpOpsBudget', 500000000));
    if (!bp) return { grid: null, work: 0, ops: 0, marg: null };
    marg = bp.marg; totOps += bp.ops;
  }
  const st = makeState(P);
  const fixed = new Int8Array(N);
  let warm = null;
  const search = (grid, depth) => {
    if (st.work > workBudget) { st.out = true; return null; }
    const pr = probe(P, st, grid, workBudget, depth <= 2 ? 120 : 40);
    if (pr === 'solved') return grid;
    if (pr === 'contradiction' || st.out) return null;
    if (depth > 0 && depth % 12 === 0) {
      for (let i = 0; i < N; i++) fixed[i] = grid[i] === U ? -1 : grid[i] === F ? 1 : 0;
      const bp2 = bpMarginals2(P, fixed, 0.3, warm ? 14 : 32, 10000000, warm);
      if (bp2) { marg = bp2.marg; totOps += bp2.ops; warm = bp2; }
    }
    const cand = [];
    for (let i = 0; i < N; i++) if (grid[i] === U) cand.push(i);
    if (!cand.length) return null;
    cand.sort((a, b) => Math.abs(marg[b] - 0.5) - Math.abs(marg[a] - 0.5) || a - b);
    const base = unknownsOf(grid);
    let bestScore = -1, bestFirst = null, bestAlt = null, bestFirstOk = false, bestAltOk = false;
    for (const i of cand.slice(0, 6)) {
      const cy = Math.floor(i / P.W), cx = i % P.W;
      const cf = grid.slice(); cf[i] = F;
      const okF = propagate(P, st, cf, workBudget, [cy], [cx]);
      const ce = grid.slice(); ce[i] = E;
      const okE = propagate(P, st, ce, workBudget, [cy], [cx]);
      if (st.out) return null;
      if (!okF && !okE) return null;
      const score = Math.min(okF ? base - unknownsOf(cf) : base + 1, okE ? base - unknownsOf(ce) : base + 1);
      if (score > bestScore) {
        bestScore = score;
        const firstIsF = marg[i] >= 0.5;
        bestFirst = firstIsF ? cf : ce;
        bestAlt = firstIsF ? ce : cf;
        bestFirstOk = firstIsF ? okF : okE;
        bestAltOk = firstIsF ? okE : okF;
      }
    }
    if (bestFirstOk) { const s = search(bestFirst, depth + 1); if (s) return s; if (st.out) return null; }
    if (bestAltOk) { const s = search(bestAlt, depth + 1); if (s) return s; }
    return null;
  };
  const sol = search(new Int8Array(N), 0);
  return { grid: sol && verifyGrid(P, sol) ? sol : null, work: st.work, ops: totOps, marg };
}
function solveBigsV7(bigs, results, ctx) {
  const BIG_BUDGET = PROP_BUDGET - (ctx.smallReserve ?? K('smallReserve', 4000000));
  const stallConf = K('stallConf', 12000);
  const bands = K('bands', [3.4, 3.3]);
  const bigState = new Map();
  // BP phase: belief propagation + core repair cracks most bigs cheaply;
  // unsolved bigs fall through to the v5 portfolio below.
  const bpStates = new Map();
  if (K('bpPhase', 1)) {
    const bpDone = (id, P, bpRes) => {
      bigState.set(id, {
        pool: newPool(), cd: null, cellVar: null,
        props: bpRes.props, confs: 0, trail: 0, decPerConf: 0, bite: 0, nVars: 0,
        mtFrac: 1, solved: true, grid: bpRes.grid, log: [{ cfg: 'BP', props: bpRes.props, r: 'sat' }],
        first: 'BP', ranked: ['BP'], score: 1e9, promising: true, mainEndConfs: 0, mainEndProps: bpRes.props, mainMtFrac: 1,
      });
      evictCNF(P);
    };
    const passCaps = K('bpPassCaps', [10000000, 14000000]);
    for (let pass = 0; pass < passCaps.length; pass++) {
      const last = pass === passCaps.length - 1;
      const order = bigs.filter(({ id }) => !bigState.has(id)).map(({ id, P }) => ({ id, P, st: bpStates.get(id) }));
      if (pass > 0) order.sort((a, b) => ((a.st ? a.st.uncertain : 1e9) - (b.st ? b.st.uncertain : 1e9)) || ((a.st ? a.st.lastCoreSize : 1e9) - (b.st ? b.st.lastCoreSize : 1e9)));
      for (const { id, P, st } of order) {
        const reserve = last ? K('bpFallbackReserve', 12000000) + K('bpRescueReserve', 70000000) : Math.min(K('bpReserve', 15000000), Math.floor(BIG_BUDGET * 0.25));
        const bpCap = Math.min(passCaps[pass], BIG_BUDGET - ctx.satProps - reserve);
        if (bpCap < 1000000) break;
        const bpRes = solveBigBP(P, bpCap, st);
        ctx.satProps += bpRes.props;
        ctx.bpOps = (ctx.bpOps || 0) + bpRes.ops;
        if (bpRes.grid) { bpDone(id, P, { ...bpRes, props: (st ? st.spentProps : 0) + bpRes.props }); bpStates.delete(id); }
        else if (bpRes.state) { bpRes.state.spentProps = (st ? st.spentProps : 0) + bpRes.props; bpStates.set(id, bpRes.state); }
      }
    }
  }
  for (const { id, P } of bigs) {
    if (bigState.has(id)) continue;
    const { cd, cellVar } = makeCDCLFor(P, CFG.A);
    let r = cd.search(1500, { ...CFG.A, probeBudget: 800000 });
    const dpc = cd.decisions / Math.max(1, cd.conflicts);
    if (r === 'budget') r = cd.search(K('probeConf2', 2500), { ...CFG.A, probeBudget: 800000 });
    ctx.satProps += cd.propagations;
    const first = dpc >= bands[0] ? 'A' : dpc >= bands[1] ? 'N' : 'L4';
    const st = {
      pool: newPool(), cd: null, cellVar: null,
      props: cd.propagations + (bpStates.get(id) ? bpStates.get(id).spentProps || 0 : 0), confs: cd.conflicts,
      trail: cd.trailLen, decPerConf: dpc, bite: cd.lvl0Max, nVars: cd.nVars,
      mtFrac: cd.maxTrail / cd.nVars,
      solved: false, grid: null, log: [],
      first, ranked: [first, ...['A', 'N', 'L4'].filter((c) => c !== first)],
    };
    st.bpUncFrac = bpStates.get(id) ? (bpStates.get(id).uncertain || 0) / (P.W * P.H) : 0;
    st.score = st.bite + 30000 * st.mtFrac;
    st.promising = st.score >= K('scoreThresh', 14000);
    st.mainEndConfs = cd.conflicts; st.mainEndProps = cd.propagations;
    if (r === 'sat') { st.grid = gridFromCD(cd, cellVar, P); st.solved = verifyGrid(P, st.grid); }
    // retention: A-band bigs keep the probe instance as their main instance
    // (exact continuation, no replay); N/L4 probe instances are disposed
    // (their checkpoint instance replaces them).
    if (!st.solved) cd.exportToPool(st.pool, 6);
    if (!st.solved && first === 'A') { st.cd = cd; st.cellVar = cellVar; }
    else cd.dispose();
    bigState.set(id, st);
  }
  const bigOrder = [...bigs].sort((a, b) => bigState.get(b.id).score - bigState.get(a.id).score || (a.id < b.id ? -1 : 1));

  const runAtt = (P, st, att, cap, importPool) => {
    const cfg = { ...CFG[att.cfg], ...(att.extra || {}), stallConf };
    const { cd, cellVar } = makeCDCLFor(P, cfg);
    if (importPool && st.pool.count) cd.importLearnts(st.pool);
    const r = cd.search(att.conflicts, { ...cfg, maxProps: cap });
    ctx.satProps += cd.propagations; st.props += cd.propagations; st.confs += cd.conflicts;
    st.log.push({ cfg: att.cfg, extra: att.extra || null, confs: cd.conflicts, props: cd.propagations, r });
    if (r === 'sat') {
      st.grid = gridFromCD(cd, cellVar, P);
      st.solved = verifyGrid(P, st.grid);
      cd.dispose();
      return true;
    }
    cd.exportToPool(st.pool, 6);
    cd.dispose();
    return false;
  };

  // mains: continue checkpoint instances in score order
  for (let i = 0; i < bigOrder.length; i++) {
    const { id, P } = bigOrder[i];
    const st = bigState.get(id);
    if (st.solved) continue;
    if (!st.cd) {
      // N/L4 bigs build their instance at main time: checkpoint segment
      // first, then the capped main search continues the same instance.
      const built = makeCDCLFor(P, CFG[st.first]);
      st.cd = built.cd; st.cellVar = built.cellVar;
      const r0 = st.cd.search(K('ckptConf', 1500), { ...CFG[st.first] });
      ctx.satProps += st.cd.propagations; st.props += st.cd.propagations; st.confs += st.cd.conflicts;
      st.mainEndConfs = st.cd.conflicts; st.mainEndProps = st.cd.propagations;
      st.mainMtFrac = st.cd.maxTrail / st.nVars;
      st.log.push({ cfg: st.first, confs: st.cd.conflicts, props: st.cd.propagations, r: 'ckpt:' + r0 });
      if (r0 === 'sat') {
        st.grid = gridFromCD(st.cd, st.cellVar, P);
        st.solved = verifyGrid(P, st.grid);
        st.cd.dispose(); st.cd = null;
        evictCNF(P);
        continue;
      }
      st.cd.exportToPool(st.pool, 6);
    }
    let reserve = K('deepenReserveTotal', 30000000);
    for (let j = i + 1; j < bigOrder.length; j++) {
      const s2 = bigState.get(bigOrder[j].id);
      if (s2.solved) continue;
      reserve += s2.promising ? K('reserveProm', 12000000) : s2.first === 'A' ? K('reserveA', 12000000) : 0;
    }
    let cap = Math.min(BIG_BUDGET - ctx.satProps - reserve, PER_BIG_PROPS - st.props);
    if (st.promising) cap = Math.min(cap, st.score >= 20000 ? K('promCap', 85000000) : st.score >= 18000 ? K('promCap2', 45000000) : K('promCap3', 30000000));
    if (!st.promising && st.first !== 'A') cap = Math.min(cap, K('shallowCap', 4000000));
    if (!st.promising && st.first === 'A') cap = Math.min(cap, K('aCap', 35000000));
    if (cap <= 0) continue; // keep cd alive for deepen phase
    const cd = st.cd;
    const cfg = { ...CFG[st.first], stallConf };
    const propsBefore = cd.propagations, confsBefore = cd.conflicts;
    const r = cd.search(220000, { ...cfg, maxProps: cd.propagations + cap });
    const dProps = cd.propagations - propsBefore, dConfs = cd.conflicts - confsBefore;
    ctx.satProps += dProps; st.props += dProps; st.confs += dConfs;
    st.log.push({ cfg: st.first, confs: dConfs, props: dProps, r });
    if (r === 'sat') {
      st.grid = gridFromCD(cd, st.cellVar, P);
      st.solved = verifyGrid(P, st.grid);
      cd.dispose(); st.cd = null;
      evictCNF(P);
    }
    // retention: unsolved main instances stay alive for the deepen phase
    // (exact continuation, no recreate replay).
    st.mainEndConfs = cd.conflicts; st.mainEndProps = cd.propagations;
    // memory bound: at most 2 finished unsolved instances stay alive; the
    // one with the least search progress (maxTrail fraction) is disposed
    // (deepen recreates it exactly if reached).
    st.mainMtFrac = cd.maxTrail / st.nVars;
    {
      const alive = bigOrder.filter((b) => { const s = bigState.get(b.id); return s.cd && !s.solved; });
      if (alive.length > 2) {
        alive.sort((a, b) => (bigState.get(a.id).mainMtFrac ?? 0) - (bigState.get(b.id).mainMtFrac ?? 0) || bigState.get(a.id).score - bigState.get(b.id).score || (a.id < b.id ? -1 : 1));
        const victim = bigState.get(alive[0].id);
        victim.cd.exportToPool(victim.pool, 6);
        victim.cd.dispose(); victim.cd = null;
        evictCNF(alive[0].P);
      }
    }
  }

  // deepen phase: continue unsolved checkpoint instances. Round 1 gives
  // every big a small continuation (ascending score); round 2 concentrates
  // the remaining budget on the bigs whose level-0 progress grew most.
  const deepenOrder = bigOrder.filter((b) => !bigState.get(b.id).solved)
    .sort((a, b) => (bigState.get(b.id).mainMtFrac || 0) - (bigState.get(a.id).mainMtFrac || 0) || bigState.get(b.id).score - bigState.get(a.id).score || (a.id < b.id ? -1 : 1));
  const deepenRun = (P, st, cap, tag) => {
    if (cap <= 0) return;
    const cd = st.cd;
    const cfg = { ...CFG[st.first], stallConf };
    const propsBefore = cd.propagations, confsBefore = cd.conflicts;
    const r = cd.search(220000, { ...cfg, maxProps: cd.propagations + cap });
    const dProps = cd.propagations - propsBefore, dConfs = cd.conflicts - confsBefore;
    ctx.satProps += dProps; st.props += dProps; st.confs += dConfs;
    st.log.push({ cfg: st.first, confs: dConfs, props: dProps, r: tag + r });
    if (r === 'sat') {
      st.grid = gridFromCD(cd, st.cellVar, P);
      st.solved = verifyGrid(P, st.grid);
      cd.dispose(); st.cd = null;
      evictCNF(P);
    }
  };
  const deepenRecreate = (P, st) => {
    const { cd, cellVar } = makeCDCLFor(P, CFG[st.first]);
    if (st.first === 'A') cd.search(K('probeConf2', 2500), { ...CFG.A, probeBudget: 800000 });
    else cd.search(K('ckptConf', 1500), { ...CFG[st.first] });
    cd.search(st.mainEndConfs, { ...CFG[st.first], stallConf, maxProps: st.mainEndProps });
    ctx.satProps += cd.propagations; st.props += cd.propagations; st.confs += cd.conflicts;
    st.cd = cd; st.cellVar = cellVar;
    st.lvl0Before = cd.lvl0Max;
  };
  for (let i = 0; i < deepenOrder.length; i++) {
    const { id, P } = deepenOrder[i];
    const st = bigState.get(id);
    if (st.solved) continue;
    if (!st.cd && (st.mainMtFrac || 0) < K('deepenSkipMtF', 0.25)) { st.trailFrac = 0; continue; }
    if (!st.cd) deepenRecreate(P, st);
    else st.lvl0Before = st.cd.lvl0Max;
    const left = deepenOrder.length - i - 1;
    const cap = Math.min(K('deepenCap1', 6000000), PER_BIG_PROPS - st.props, BIG_BUDGET - ctx.satProps - K('deepenReserve', 6000000) * left - K('deepen2Seed', 8000000));
    deepenRun(P, st, cap, 'deepen1:');
    if (st.cd) {
      st.deepen1EndConfs = st.cd.conflicts; st.deepen1EndProps = st.cd.propagations; st.trailFrac = st.cd.trailLen / st.nVars;
      if (st.trailFrac < 0.15) { st.cd.exportToPool(st.pool, 6); st.cd.dispose(); st.cd = null; }
    }
  }
  const round2 = deepenOrder.filter((b) => { const s = bigState.get(b.id); return !s.solved && (s.cd || (s.trailFrac || 0) >= 0.15); })
    .sort((a, b) => {
      const sa = bigState.get(a.id), sb = bigState.get(b.id);
      return (sb.trailFrac || 0) - (sa.trailFrac || 0) || sb.score - sa.score || (a.id < b.id ? -1 : 1);
    });
  for (let i = 0; i < round2.length; i++) {
    const { id, P } = round2[i];
    const st = bigState.get(id);
    const left = round2.length - i - 1;
    if (!st.cd) {
      deepenRecreate(P, st);
      // replay deepen round 1 as well
      const cd = st.cd;
      const pb = cd.propagations;
      cd.search(st.deepen1EndConfs ?? st.mainEndConfs, { ...CFG[st.first], stallConf, maxProps: st.deepen1EndProps ?? st.mainEndProps });
      ctx.satProps += cd.propagations - pb; st.props += cd.propagations - pb;
    }
    const rankCaps = K('deepenRankCaps', [25000000, 15000000, 10000000, 5000000]);
    let cap = Math.min(rankCaps[Math.min(i, rankCaps.length - 1)], PER_BIG_PROPS - st.props, BIG_BUDGET - ctx.satProps - K('rescueReserve', 70000000));
    if ((st.bpUncFrac || 0) > K('deepen2UncThresh', 0.12)) cap = Math.min(cap, K('deepen2UncCap', 8000000)); // BP-hopeless: deepen2 rarely cracks, save wall
    deepenRun(P, st, cap, 'deepen2:');
    if (st.cd) { st.cd.exportToPool(st.pool, 6); st.cd.dispose(); st.cd = null; }
  }
  for (const { id } of deepenOrder) {
    const st = bigState.get(id);
    if (st.cd) { st.cd.exportToPool(st.pool, 6); st.cd.dispose(); st.cd = null; }
  }

  // mid-score concentration: long first-cfg attempts with pool import
  const mid = bigOrder.filter((b) => { const s = bigState.get(b.id); return !s.solved && s.score >= K('midThresh', 10000); });
  for (const { id, P } of mid) {
    const st = bigState.get(id);
    const cap = Math.min(K('midProps', 70000000), PER_BIG_PROPS - st.props, BIG_BUDGET - ctx.satProps - K('rescueReserve', 70000000));
    if (cap <= 0) break;
    runAtt(P, st, { cfg: st.first, conflicts: 200000 }, cap, true);
  }
  // config-switch attempts for unsolved promising/mid bigs
  for (const { id, P } of bigOrder) {
    const st = bigState.get(id);
    if (st.solved || st.score < K('midThresh', 10000)) continue;
    const cap = Math.min(K('altProps', 45000000), PER_BIG_PROPS - st.props, BIG_BUDGET - ctx.satProps - K('rescueReserve', 70000000));
    if (cap <= 0) break;
    runAtt(P, st, { cfg: st.ranked[1], conflicts: 140000 }, cap, true);
  }
  // rescue phase (round 8 merge): leftover budget on unsolved bigs.
  // Lever order from the parallel candidate (proven on set3 i010 / set6 i009):
  // BP decimation (damp .55) -> BP-guided DFS -> decimation (damp .3) ->
  // BP-guided DFS (bigger) -> rotating CDCL attempts with pool import.
  // Bigs ordered by BP polarized fraction (most BP-confident first).
  {
    const rescueLeft = () => BIG_BUDGET - ctx.satProps;
    const WORK_CHARGE = K('workCharge', 140); // props charged per v1 work unit
    for (const { id, P } of bigOrder) {
      const st = bigState.get(id);
      if (st.solved) continue;
      st.bpState = bpStates.get(id) || null;
      const bp = bpMarginals(P, K('bpOpsBudget', 500000000), 100, 0.3, 0);
      if (bp) {
        st.bpMarg = bp.marg;
        ctx.bpOps = (ctx.bpOps || 0) + bp.ops;
        let pol = 0;
        for (let i = 0; i < bp.marg.length; i++) if (Math.abs(bp.marg[i] - 0.5) >= 0.495) pol++;
        st.polFrac = pol / bp.marg.length;
      } else st.polFrac = 0;
    }
    const leverOrder = () => bigOrder.filter((b) => !bigState.get(b.id).solved)
      .sort((a, b) => (bigState.get(b.id).polFrac || 0) - (bigState.get(a.id).polFrac || 0) || (a.id < b.id ? -1 : 1));
    const rescueBPD = (P, st, damp, tag) => {
      const left = rescueLeft();
      if (left <= 0) return;
      if (st.props > K('rescueCeil', 130000000)) return;
      const opsLeft = K('bpOpsTotal', 260000000) - (ctx.bpdOps || 0);
      if (opsLeft < 20000000) return;
      const cap = Math.min(K('bpDecCap', 6500000), left);
      const res = solveBigBPDec(P, cap, damp, Math.min(K('bpDecOpsCap', 80000000), opsLeft));
      ctx.satProps += res.props; st.props += res.props;
      ctx.bpdOps = (ctx.bpdOps || 0) + res.ops;
      ctx.bpOps = (ctx.bpOps || 0) + res.ops;
      if (res.marg) st.bpMarg = res.marg;
      st.log.push({ cfg: tag, props: res.props, r: res.grid ? 'sat' : 'budget' });
      if (res.grid) { st.grid = res.grid; st.solved = true; }
    };
    const rescueBPDFS = (P, st, workCapWanted, tag) => {
      const left = rescueLeft();
      const ceilLeft = K('rescueCeil', 130000000) - st.props;
      const workCap = Math.min(workCapWanted, Math.floor(left / WORK_CHARGE), Math.floor(ceilLeft / WORK_CHARGE));
      if (workCap <= 0) return;
      const res = solveBigBPDFS(P, workCap, null);
      const charge = res.work * WORK_CHARGE;
      ctx.satProps += charge; st.props += charge;
      ctx.bpOps = (ctx.bpOps || 0) + res.ops;
      if (res.marg) st.bpMarg = res.marg;
      st.log.push({ cfg: tag, props: charge, r: res.grid ? 'sat' : 'budget' });
      if (res.grid) { st.grid = res.grid; st.solved = true; }
    };
    for (const { id, P } of leverOrder()) {
      if (rescueLeft() < 500000) break;
      rescueBPD(P, bigState.get(id), 0.55, 'BPDa');
      evictCNF(P);
    }
    for (const { id, P } of leverOrder()) {
      if (rescueLeft() < 500000) break;
      rescueBPDFS(P, bigState.get(id), K('bpdfsWork', 420000), 'BPDFSa');
      evictCNF(P);
    }
    for (const { id, P } of leverOrder()) {
      if (rescueLeft() < 500000) break;
      rescueBPD(P, bigState.get(id), 0.3, 'BPDb');
      evictCNF(P);
    }
    for (const { id, P } of leverOrder()) {
      if (rescueLeft() < 500000) break;
      if ((ctx.bpOps || 0) > K('bpOpsCeil', 900000000)) break;
      rescueBPDFS(P, bigState.get(id), K('bpdfsWork2', 450000), 'BPDFSb');
      evictCNF(P);
    }
    // rotating CDCL attempts (BP-seeded / phase-diverse, pool import) +
    // resumed BP-repair attempts, fair-share caps, until budget runs out
    const rot = [
      { cfg: 'N', extra: (st) => ({ bpMarg: st.bpMarg, bpAct: 'pol' }) },
      { cfg: 'L4', extra: () => ({ phaseHash: 7 }) },
      { cfg: 'B', extra: () => ({}) },
      { cfg: 'N', extra: (st) => ({ bpMarg: st.bpMarg, bpAct: 'unc' }) },
      { cfg: 'D', extra: () => ({}) },
      { cfg: 'A', extra: () => ({ phaseHash: 13 }) },
      { cfg: 'C', extra: () => ({}) },
      { cfg: 'L4', extra: () => ({ laDecideMaxLevel: 8 }) },
      { cfg: 'N', extra: () => ({ phaseHash: 29 }) },
      { cfg: 'B', extra: (st) => ({ bpMarg: st.bpMarg, bpAct: 'pol' }) },
    ];
    let guard = 0;
    while (rescueLeft() > 1000000 && guard++ < 300) {
      const unsolved = leverOrder();
      if (!unsolved.length) break;
      let progressed = false;
      for (const { id, P } of unsolved) {
        const st = bigState.get(id);
        if (st.solved) continue;
        if ((st.polFrac || 0) < K('hopelessPol', 0.85) && st.props > K('hopelessProps', 50000000)) continue; // rotating CDCL never cracks these; save wall
        const left = rescueLeft();
        if (left <= 1000000) break;
        const fair = Math.floor(left / unsolved.length);
        const cap = Math.min(K('rescueCap', 12000000), PER_BIG_PROPS - st.props, Math.max(fair, 0), left);
        if (cap < 1000000) continue;
        const k = st.rescueK || 0;
        st.rescueK = k + 1;
        if (k % 3 === 2 && (ctx.bpOps || 0) <= K('bpOpsCeil', 900000000)) {
          const bpRes = solveBigBP(P, cap, st.bpState || null);
          ctx.satProps += bpRes.props; st.props += bpRes.props;
          ctx.bpOps = (ctx.bpOps || 0) + bpRes.ops;
          st.log.push({ cfg: 'BP-rescue', props: bpRes.props, r: bpRes.grid ? 'sat' : 'budget' });
          if (bpRes.grid) { st.grid = bpRes.grid; st.solved = true; }
          else if (bpRes.state) st.bpState = bpRes.state;
        } else {
          const v = rot[k % rot.length];
          runAtt(P, st, { cfg: v.cfg, conflicts: 400000, extra: v.extra(st) }, cap, true);
        }
        evictCNF(P);
        progressed = true;
      }
      if (!progressed) break;
    }
  }
  for (const { id, P } of bigOrder) {
    const st = bigState.get(id);
    results.set(id, { solved: st.solved, grid: st.grid });
    evictCNF(P);
  }
  return { bigOrder, bigState };
}

function solveBigs(bigs, results, ctx) {
  return solveBigsV7(bigs, results, ctx);
}

function solveSet(instances) {
  const results = new Map();
  const isBig = (P) => Math.max(P.W, P.H) >= 55;
  let v1Spent = 0, satProps = 0;
  const smalls = instances.filter(({ P }) => !isBig(P))
    .sort((a, b) => a.P.W * a.P.H - b.P.W * b.P.H || (a.id < b.id ? -1 : 1));
  const bigs = instances.filter(({ P }) => isBig(P));
  // v1 lean pass
  for (const { id, P } of smalls) {
    const b = Math.min(Math.max(20000, P.W * P.H * 12), V1_TOTAL_BUDGET - v1Spent);
    const r = solveV1(P, Math.max(b, 0));
    v1Spent += r.work;
    results.set(id, { solved: r.solved, grid: r.grid });
  }
  // v1 concentrated pass for unsolved smalls
  const unsolvedSmalls = smalls.filter(({ id }) => !results.get(id).solved)
    .sort((a, b) => unknownsOf(results.get(a.id).grid) - unknownsOf(results.get(b.id).grid) || (a.id < b.id ? -1 : 1));
  for (let i = 0; i < unsolvedSmalls.length; i++) {
    const { id, P } = unsolvedSmalls[i];
    const remain = V1_TOTAL_BUDGET - v1Spent;
    if (remain <= 0) break;
    const b = i === unsolvedSmalls.length - 1 ? remain : Math.min(remain, Math.max(Math.floor(remain * 0.6), 300000));
    const r = solveV1(P, b);
    v1Spent += r.work;
    const prev = results.get(id);
    results.set(id, { solved: r.solved, grid: r.solved ? r.grid : prev.grid });
  }
  const hardSmalls = smalls.some(({ id }) => !results.get(id).solved);
  const ctx = { satProps, smallReserve: hardSmalls ? K('hardSmallReserve', 30000000) : K('smallReserve', 4000000) };
  const { bigOrder, bigState } = solveBigs(bigs, results, ctx);
  satProps = ctx.satProps;
  const bigsSatProps = satProps;
  // SAT fallback for v1-failed smalls with leftover budget: dpc-probe picks
  // the config; stall exit bounds waste on hopeless ones.
  const fbBands = K('bands', [3.4, 3.3]);
  for (const { id, P } of smalls) {
    if (results.get(id).solved || satProps >= PROP_BUDGET) continue;
    // BP attempt first: cracks hard mids cheaply when BP polarizes well
    {
      const bpRes = solveBigBP(P, Math.min(K('bpMidCap', 6000000), PROP_BUDGET - satProps));
      satProps += bpRes.props;
      if (bpRes.grid) { results.set(id, { solved: true, grid: bpRes.grid }); evictCNF(P); continue; }
    }
    const pool = newPool();
    let first = 'N';
    {
      const { cd, cellVar } = makeCDCLFor(P, CFG.A);
      const r = cd.search(1500, { ...CFG.A, probeBudget: 800000 });
      satProps += cd.propagations;
      const dpc = cd.decisions / Math.max(1, cd.conflicts);
      first = dpc >= fbBands[0] ? 'A' : dpc >= fbBands[1] ? 'N' : 'L4';
      if (r === 'sat') {
        const grid = gridFromCD(cd, cellVar, P);
        if (verifyGrid(P, grid)) results.set(id, { solved: true, grid });
      }
      cd.dispose();
    }
    if (results.get(id).solved) continue;
    const ranked = [first, ...['A', 'N', 'L4'].filter((c) => c !== first)];
    for (let ai = 0; ai < ranked.length; ai++) {
      if (satProps >= PROP_BUDGET) break;
      const cfg = { ...CFG[ranked[ai]], stallConf: K('stallConf', 30000) };
      const { cd, cellVar } = makeCDCLFor(P, cfg);
      if (ai > 0 && pool.count) cd.importLearnts(pool);
      const r = cd.search(K('fbConf', 160000), { ...cfg, maxProps: PROP_BUDGET - satProps });
      satProps += cd.propagations;
      if (r === 'sat') {
        const grid = gridFromCD(cd, cellVar, P);
        if (verifyGrid(P, grid)) results.set(id, { solved: true, grid });
        cd.dispose();
        break;
      }
      cd.exportToPool(pool, 6);
      cd.dispose();
    }
    evictCNF(P);
  }
  // well-formed fill for anything still unsolved
  for (const { id, P } of instances) {
    const r = results.get(id);
    if (!r.solved && !r.grid) {
      const v = solveV1(P, 25000);
      r.grid = v.grid;
      if (v.solved && verifyGrid(P, v.grid)) r.solved = true;
    }
    if (!r.grid) r.grid = new Int8Array(P.W * P.H).fill(E);
  }
  solveSet.lastStats = {
    satProps, v1Spent, bigsSatProps, smallsSatProps: satProps - bigsSatProps, bpOps: ctx.bpOps || 0, bpdOps: ctx.bpdOps || 0,
    bigs: bigOrder.map(({ id }) => {
      const st = bigState.get(id);
      return { id, trail: st.trail, decPerConf: +st.decPerConf.toFixed(2), first: st.first, solved: st.solved, props: st.props, confs: st.confs, log: st.log, probes: st.probes || null, ranked: st.ranked || null, bite: st.bite ?? null, score: Math.round(st.score), mtFrac: +(st.mtFrac||0).toFixed(3), mainMtFrac: +(st.mainMtFrac||0).toFixed(3), trailFrac: +(st.trailFrac||0).toFixed(3) };
    }),
  };
  return results;
}

function main() {
  const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR || '/input';
  const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const ids = readdirSync(INPUT_DIR).sort().filter((id) => existsSync(join(INPUT_DIR, id, 'puzzle.txt')));
  const instances = ids.map((id) => ({ id, P: parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8')) }));
  const results = solveSet(instances);
  for (const { id, P } of instances) {
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridText(P, results.get(id).grid));
  }
}

main();
