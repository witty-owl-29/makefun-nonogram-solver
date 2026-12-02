// Nonogram solver: portfolio of (1) exact line-DP propagation + probing + DFS for
// small/mid puzzles and (2) a CDCL SAT solver over an order-encoded automaton
// encoding of the line constraints for the 60-70 tier. All budgets are counted in
// work units (line solves / propagations / conflicts), never wall-clock time, so
// repeated runs are byte-identical. Cells: 0 unknown, 1 filled, 2 empty.
import { readFileSync, readdirSync, mkdirSync, writeFileSync, existsSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;
const COUNT_CAP = 1000000;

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
  const key = (isRow ? 'r' : 'c') + idx + ':' + Array.from(view).join('');
  st.work++;
  let r = st.cache.get(key);
  if (!r) {
    r = lineSolve(view, isRow ? P.rows[idx] : P.cols[idx], st.sc);
    if (st.cache.size >= 40000) {
      let drop = 10000;
      for (const k of st.cache.keys()) { st.cache.delete(k); if (--drop <= 0) break; }
    }
    st.cache.set(key, r);
  }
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
  constructor() { this.nVars = 0; this.data = new Int32Array(1 << 20); this.len = 0; this.nClauses = 0; }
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
  }
}

function encodeLine(cnf, cells, clue) {
  const L = cells.length, k = clue.length;
  const scr = new Int32Array(8);
  if (k === 0) { for (const c of cells) { scr[0] = lit(c, true); cnf.addFrom(scr, 1); } return; }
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
  {
    const fwd = new Uint8Array((L + 1) * (M + 1));
    fwd[0] = 1;
    for (let i = 0; i < L; i++) for (let q = 0; q <= M; q++) {
      if (!fwd[i * (M + 1) + q]) continue;
      if (fValid[q]) fwd[(i + 1) * (M + 1) + q + 1] = 1;
      if (eValid[q]) fwd[(i + 1) * (M + 1) + q + eDelta[q]] = 1;
    }
    const bwd = new Uint8Array((L + 1) * (M + 1));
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
}

function buildCNF(P) {
  const cnf = new CNF();
  const cellVar = new Int32Array(P.W * P.H);
  for (let i = 0; i < P.W * P.H; i++) cellVar[i] = cnf.newVar();
  const rowCells = [], colCells = [];
  for (let y = 0; y < P.H; y++) {
    rowCells.length = 0;
    for (let x = 0; x < P.W; x++) rowCells.push(cellVar[y * P.W + x]);
    encodeLine(cnf, rowCells, P.rows[y]);
  }
  for (let x = 0; x < P.W; x++) {
    colCells.length = 0;
    for (let y = 0; y < P.H; y++) colCells.push(cellVar[y * P.W + x]);
    encodeLine(cnf, colCells, P.cols[x]);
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
class CDCL {
  constructor(cnf, opts = {}) {
    const n = cnf.nVars;
    this.nVars = n;
    this.assigns = new Int8Array(n); // 0 undef, 1 var true, 2 var false
    this.level = new Int32Array(n);
    this.reason = new Int32Array(n).fill(-1);
    this.phase = new Int8Array(n);
    this.activity = new Float64Array(n);
    this.seen = new Uint8Array(n);
    this.trail = [];
    this.trailLim = [];
    this.qhead = 0;
    this.ok = true;
    this.conflicts = 0; this.decisions = 0; this.propagations = 0;
    this.varInc = 1; this.claInc = 1;
    this.varDecay = 0.95;
    this.keepLbd = opts.keepLbd;
    this.cellVarsArr = opts.cellVars ? Array.from(opts.cellVars) : null;
    this.cellVarSet = opts.cellVars ? new Set(opts.cellVars) : null;
    this.probeRank = null;
    if (opts.probeOrder && opts.cellVars) {
      this.probeRank = new Int32Array(n);
      opts.probeOrder.forEach((v, i) => { this.probeRank[v] = i; });
    }
    if (opts.initPhase) for (let v = 0; v < n; v++) this.phase[v] = opts.initPhase[v];
    // clause pool: [size, learnt?, lbd, activityBits, lits...]
    // Pre-sized to the CNF plus learnt headroom (no doubling copies).
    this.pool = new Int32Array(cnf.len + 3 * cnf.nClauses + (1 << 20));
    this.poolF = new Float32Array(this.pool.buffer);
    this.poolLen = 0;
    this.learnts = [];
    // Watch / implication lists live in two flat arenas (per-lit segment
    // offset/len/cap). One Int32Array per literal cost ~460k JS objects.
    this.wArena = new Int32Array(1 << 16); this.wArenaLen = 0;
    this.wOff = new Int32Array(2 * n).fill(-1);
    this.wLen = new Int32Array(2 * n);
    this.wCap = new Int32Array(2 * n);
    this.iArena = new Int32Array(1 << 16); this.iArenaLen = 0;
    this.iOff = new Int32Array(2 * n).fill(-1);
    this.iLen = new Int32Array(2 * n);
    this.iCap = new Int32Array(2 * n);
    // VSIDS heap
    this.heap = new Int32Array(n);
    this.heapPos = new Int32Array(n);
    for (let v = 0; v < n; v++) { this.heap[v] = v; this.heapPos[v] = v; }
    this.heapSize = n;
    for (let p = 0; p < cnf.len;) {
      const sz = cnf.data[p];
      if (sz === 1) { if (!this.enqueue(cnf.data[p + 1])) this.ok = false; }
      else this.addClauseFlat(cnf.data, p + 1, sz, false);
      p += 1 + sz;
    }
    if (this.ok) { const c = this.propagate(); if (c !== -1) this.ok = false; }
    this.lastProbe = new Int32Array(n).fill(-1000000000);
    this.searchStarted = false;
    // Probe implication marks (epoch per literal) + reusable lit lists.
    this.pmMark = new Int32Array(2 * n);
    this.pmEpoch = 0;
    this.pmListA = [];
    this.pmListB = [];
  }
  // Release backing stores promptly (attempts allocate ~60MB external each;
  // detached buffers return memory without waiting for GC).
  dispose() {
    const kill = (ta) => { try { if (ta && ta.buffer && ta.buffer.transfer) ta.buffer.transfer(0); } catch {} };
    kill(this.pool); kill(this.wArena); kill(this.iArena);
    kill(this.wOff); kill(this.wLen); kill(this.wCap);
    kill(this.iOff); kill(this.iLen); kill(this.iCap);
    kill(this.level); kill(this.reason); kill(this.heap); kill(this.heapPos);
    kill(this.activity); kill(this.assigns); kill(this.phase); kill(this.seen);
    kill(this.pmMark); kill(this.lastProbe); kill(this.probeRank);
    this.learnts = []; this.trail = []; this.trailLim = [];
  }
  poolPush(x) {
    if (this.poolLen >= this.pool.length) {
      const np = new Int32Array(this.pool.length * 2);
      np.set(this.pool);
      this.pool = np;
      this.poolF = new Float32Array(np.buffer);
    }
    this.pool[this.poolLen++] = x;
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
    this.trail.push(p);
    return true;
  }
  wPush(l, off, blocker) {
    const len = this.wLen[l];
    if (len + 2 > this.wCap[l]) {
      const ncap = Math.max(len + 2, this.wCap[l] + (this.wCap[l] >> 1), 4);
      if (this.wArenaLen + ncap > this.wArena.length) {
        let cap = this.wArena.length;
        while (cap < this.wArenaLen + ncap) cap += cap >> 1;
        const na = new Int32Array(cap);
        na.set(this.wArena);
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
      const ncap = Math.max(len + 2, this.iCap[l] + (this.iCap[l] >> 1), 4);
      if (this.iArenaLen + ncap > this.iArena.length) {
        let cap = this.iArena.length;
        while (cap < this.iArenaLen + ncap) cap += cap >> 1;
        const na = new Int32Array(cap);
        na.set(this.iArena);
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
    const off = this.poolLen;
    this.poolPush(lits.length);
    this.poolPush(learnt ? 1 : 0);
    this.poolPush(0);
    this.poolPush(0);
    for (const l of lits) this.poolPush(l);
    return this.registerClause(off, lits.length, learnt);
  }
  addClauseFlat(data, start, size, learnt) {
    const off = this.poolLen;
    this.poolPush(size);
    this.poolPush(learnt ? 1 : 0);
    this.poolPush(0);
    this.poolPush(0);
    for (let i = 0; i < size; i++) this.poolPush(data[start + i]);
    return this.registerClause(off, size, learnt);
  }
  propagate() {
    const pool = this.pool;
    const assigns = this.assigns;
    const level = this.level, reason = this.reason, trail = this.trail;
    const curLevel = this.trailLim.length;
    while (this.qhead < trail.length) {
      const p = trail[this.qhead++];
      this.propagations++;
      const iBase = this.iOff[p], imLen = this.iLen[p], iA = this.iArena;
      for (let i = 0; i < imLen; i += 2) {
        const q = iA[iBase + i];
        const a = assigns[q >> 1];
        if (a === 0) {
          assigns[q >> 1] = (q & 1) === 1 ? 2 : 1;
          level[q >> 1] = curLevel;
          reason[q >> 1] = iA[iBase + i + 1];
          trail.push(q);
        } else if (a !== ((q & 1) + 1)) {
          this.qhead = trail.length; return iA[iBase + i + 1];
        }
      }
      const wBase = this.wOff[p];
      let arena = this.wArena;
      let wsLen = this.wLen[p];
      let i = 0, j = 0;
      while (i < wsLen) {
        const blocker = arena[wBase + i + 1];
        const ba = assigns[blocker >> 1];
        if (ba === ((blocker & 1) + 1)) { arena[wBase + j] = arena[wBase + i]; arena[wBase + j + 1] = blocker; i += 2; j += 2; continue; }
        const off = arena[wBase + i];
        const size = pool[off];
        const base = off + 4;
        if (pool[base] === (p ^ 1)) { pool[base] = pool[base + 1]; pool[base + 1] = p ^ 1; }
        const first = pool[base];
        const fa = assigns[first >> 1];
        if (fa === ((first & 1) + 1)) {
          arena[wBase + j] = off; arena[wBase + j + 1] = first; i += 2; j += 2; continue;
        }
        let found = false;
        for (let k = 2; k < size; k++) {
          const lk = pool[base + k];
          const ka = assigns[lk >> 1];
          if (ka === 0 || ka === ((lk & 1) + 1)) {
            pool[base + 1] = lk; pool[base + k] = p ^ 1;
            this.wPush(lk ^ 1, off, first);
            arena = this.wArena;
            found = true; break;
          }
        }
        if (found) { i += 2; continue; }
        arena[wBase + j] = off; arena[wBase + j + 1] = blocker; i += 2; j += 2;
        if (fa !== 0) {
          while (i < wsLen) { arena[wBase + j] = arena[wBase + i]; arena[wBase + j + 1] = arena[wBase + i + 1]; i += 2; j += 2; }
          this.wLen[p] = j;
          this.qhead = trail.length;
          return off;
        }
        assigns[first >> 1] = (first & 1) === 1 ? 2 : 1;
        level[first >> 1] = curLevel;
        reason[first >> 1] = off;
        trail.push(first);
      }
      this.wLen[p] = j;
    }
    return -1;
  }
  bumpVar(v) {
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) {
      for (let i = 0; i < this.nVars; i++) this.activity[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    this.heapUp(v);
  }
  heapLess(a, b) { // true if a should be above b
    const aa = this.activity[a], ab = this.activity[b];
    return aa > ab || (aa === ab && a < b);
  }
  heapUp(v) {
    let i = this.heapPos[v];
    if (i < 0 || i >= this.heapSize) return;
    while (i > 0) {
      const par = (i - 1) >> 1;
      if (!this.heapLess(this.heap[i], this.heap[par])) break;
      const t = this.heap[i]; this.heap[i] = this.heap[par]; this.heap[par] = t;
      this.heapPos[this.heap[i]] = i; this.heapPos[this.heap[par]] = par;
      i = par;
    }
  }
  heapDown(i) {
    for (;;) {
      let l = 2 * i + 1, r = l + 1, best = i;
      if (l < this.heapSize && this.heapLess(this.heap[l], this.heap[best])) best = l;
      if (r < this.heapSize && this.heapLess(this.heap[r], this.heap[best])) best = r;
      if (best === i) break;
      const t = this.heap[i]; this.heap[i] = this.heap[best]; this.heap[best] = t;
      this.heapPos[this.heap[i]] = i; this.heapPos[this.heap[best]] = best;
      i = best;
    }
  }
  heapInsert(v) {
    if (this.heapPos[v] >= 0 && this.heapPos[v] < this.heapSize && this.heap[this.heapPos[v]] === v) return;
    const i = this.heapSize++;
    this.heap[i] = v; this.heapPos[v] = i;
    this.heapUp(v);
  }
  pickVar() {
    while (this.heapSize > 0) {
      const v = this.heap[0];
      this.heapSize--;
      if (this.heapSize > 0) { this.heap[0] = this.heap[this.heapSize]; this.heapPos[this.heap[0]] = 0; this.heapDown(0); }
      this.heapPos[v] = -1;
      if (this.assigns[v] === UNDEF) return v;
    }
    return -1;
  }
  cancelUntil(level) {
    if (this.trailLim.length <= level) return;
    const target = this.trailLim[level];
    for (let i = this.trail.length - 1; i >= target; i--) {
      const v = this.trail[i] >> 1;
      this.phase[v] = this.assigns[v] === TRUE ? 1 : 0;
      this.assigns[v] = UNDEF;
      this.reason[v] = -1;
      this.heapInsert(v);
    }
    this.trail.length = target;
    this.trailLim.length = level;
    this.qhead = this.trail.length;
  }
  analyze(conflOff) {
    // Scratch buffers reused across conflicts (callers consume `learnt`
    // before the next analyze call).
    const learnt = this.learntScratch || (this.learntScratch = []);
    learnt.length = 1;
    learnt[0] = 0;
    const seen = this.seen;
    let pathC = 0;
    let p = -1;
    let idx = this.trail.length - 1;
    let off = conflOff;
    do {
      if (this.pool[off + 1]) this.bumpClause(off);
      const size = this.pool[off], base = off + 4;
      for (let k = 0; k < size; k++) {
        const q = this.pool[base + k];
        const v = q >> 1;
        if (p !== -1 && v === (p >> 1)) continue;
        if (!seen[v] && this.level[v] > 0) {
          seen[v] = 1;
          this.bumpVar(v);
          if (this.level[v] >= this.trailLim.length) pathC++;
          else learnt.push(q);
        }
      }
      while (!seen[this.trail[idx] >> 1]) idx--;
      p = this.trail[idx--];
      seen[p >> 1] = 0;
      pathC--;
      off = this.reason[p >> 1];
    } while (pathC > 0);
    learnt[0] = p ^ 1;
    // learnt minimization (recursive, MiniSat-style)
    const minimized = this.minimize(learnt);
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
    if (learnt.length <= 2) {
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
    let ok = true;
    while (stack.length) {
      const p = stack.pop();
      const off = this.reason[p >> 1];
      if (off === -1) { ok = false; break; }
      const size = this.pool[off], base = off + 4;
      for (let k = 0; k < size; k++) {
        const q = this.pool[base + k];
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
    for (const off of this.learnts) {
      const lbd = this.pool[off + 2];
      if (lbd > maxLbd) continue;
      const size = this.pool[off];
      const lits = Array.from(this.pool.subarray(off + 4, off + 4 + size));
      const key = lits.slice().sort((a, b) => a - b).join(',');
      if (pool.keys.has(key)) continue;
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
      for (const l of lits) pool.data[pool.len++] = l;
      pool.count++;
    }
    if (pool.count > 24000) {
      const recs = [];
      for (let p = 0; p < pool.len;) {
        const size = pool.data[p];
        recs.push({ start: p, size, lbd: pool.data[p + 1] });
        p += 2 + size;
      }
      recs.sort((a, b) => a.lbd - b.lbd || a.size - b.size || a.start - b.start);
      const keep = recs.slice(0, 24000);
      keep.sort((a, b) => a.start - b.start);
      const nd = new Int32Array(pool.data.length);
      let w = 0;
      const keys = new Set();
      for (const r of keep) {
        const lits = Array.from(pool.data.subarray(r.start + 2, r.start + 2 + r.size));
        keys.add(lits.slice().sort((a, b) => a - b).join(','));
        nd[w++] = r.size;
        nd[w++] = r.lbd;
        for (const l of lits) nd[w++] = l;
      }
      pool.data = nd;
      pool.len = w;
      pool.count = keep.length;
      pool.keys = keys;
    }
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
    for (const v of candidates) this.lastProbe[v] = this.conflicts;
    const startProps = this.propagations;
    const probeSide = (l, list) => {
      const mark = this.trail.length;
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
      for (let i = mark; i < this.trail.length; i++) list.push(this.trail[i]);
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
        const epoch = ++this.pmEpoch;
        for (const y of setB) this.pmMark[y] = epoch;
        // binary nogoods: v-side implications of cell vars
        let nb = 0;
        for (const y of setA) {
          if ((y >> 1) === v) continue;
          if (nb < 24 && this.cellVarSet && this.cellVarSet.has(y >> 1)) {
            this.addClause([lit(v, true), y], true); nb++;
          }
        }
        nb = 0;
        for (const y of setB) {
          if ((y >> 1) === v) continue;
          if (nb < 24 && this.cellVarSet && this.cellVarSet.has(y >> 1)) {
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
      this.trailLim.push(this.trail.length);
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
    cands.sort((a, b) => this.activity[b] - this.activity[a] || a - b);
    const top = cands.slice(0, M);
    const decLits = [];
    for (let i = 0; i < baseLevel; i++) decLits.push(this.trail[this.trailLim[i]]);
    let bestLit = -1, bestScore = -1;
    const merges = [];
    const probeSide = (l, list) => {
      const mark = this.trail.length;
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
      for (let i = mark; i < this.trail.length; i++) list.push(this.trail[i]);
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
        if (this.pmMark[y] === epoch && this.assigns[y >> 1] === UNDEF && added < 6) {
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
    const probe = !!opts.probe;
    const probeEvery = opts.probeEvery || 8000;
    const probeK = opts.probeK || 200;
    const probeBudget = opts.probeBudget || 2000000;
    let nextProbe = probeEvery;
    let nextVivify = opts.vivifyEvery || 8000;
    const runProbe = () => {
      const cands = (this.cellVarsArr || []).filter((v) => this.assigns[v] === UNDEF);
      cands.sort((a, b) => this.activity[b] - this.activity[a] || a - b);
      const r = this.probeRound(cands.slice(0, probeK), probeBudget);
      return r === 'unsat' ? 'unsat' : null;
    };
    if (probe && !this.searchStarted) {
      this.searchStarted = true;
      const r = runProbe();
      if (r) return r;
      if (this.trail.length >= this.nVars) return 'sat';
    }
    let nextReduce = this.conflicts + (opts.reduceEvery || 2000);
    let pendingConfl = -1;
    let lastLa = -1000000;
    const gluQ = 50, gluF = 1.1;
    const lbdQueue = new Int32Array(gluQ);
    let lbdQHead = 0, lbdQSize = 0, lbdQSum = 0, lbdGlobalSum = 0, lbdGlobalN = 0;
    for (;;) {
      const confl = pendingConfl !== -1 ? pendingConfl : this.propagate(); pendingConfl = -1;
      if (confl !== -1) {
        this.conflicts++;
        if (this.trailLim.length === 0) return 'unsat';
        const { learnt, btLevel, lbd } = this.analyze(confl);
        this.cancelUntil(btLevel);
        if (learnt.length === 1) {
          if (!this.enqueue(learnt[0])) return 'unsat';
        } else {
          const off = this.addClause(learnt, true);
          this.pool[off + 2] = lbd;
          this.enqueue(learnt[0], off);
        }
        this.varInc *= 1 / this.varDecay;
        this.claInc *= 1 / 0.999;
        if (this.conflicts >= maxConflicts) return 'budget';
        if (opts.maxProps && this.propagations >= opts.maxProps) return 'budget';
        if (lbdQSize === gluQ) lbdQSum -= lbdQueue[lbdQHead];
        else lbdQSize++;
        lbdQueue[lbdQHead] = lbd; lbdQSum += lbd; lbdQHead = (lbdQHead + 1) % gluQ;
        lbdGlobalSum += lbd; lbdGlobalN++;
        if (lbdQSize === gluQ && lbdQSum / gluQ > gluF * (lbdGlobalSum / lbdGlobalN) && this.trailLim.length > 0) {
          this.cancelUntil(0);
          lbdQSize = 0; lbdQSum = 0; lbdQHead = 0;
        }
        if (this.conflicts >= nextReduce) {
          this.reduceDB();
          nextReduce = this.conflicts + (opts.reduceEvery || 2000);
        }
        if (probe && this.conflicts >= nextProbe && this.trailLim.length === 0) {
          const r = runProbe();
          if (r) return r;
          nextProbe = this.conflicts + probeEvery;
          if (this.trail.length >= this.nVars) return 'sat';
        }
        if (opts.vivify && this.conflicts >= nextVivify && this.trailLim.length === 0) {
          const r = this.vivifyRound(opts.vivifyBudget || 2000000);
          if (r === 'unsat') return 'unsat';
          nextVivify = this.conflicts + (opts.vivifyEvery || 8000);
          if (this.trail.length >= this.nVars) return 'sat';
        }
      } else {
        let decLit = -1;
        if (opts.laProbe && this.trailLim.length <= (opts.laMaxLevel ?? 16) && this.decisions - lastLa >= (opts.laEvery ?? 40)) {
          lastLa = this.decisions;
          const r = this.laProbe(opts.laM ?? 24, opts.laBudget ?? 300000);
          if (r.unsat) return 'unsat';
          if (r.confl !== undefined) { pendingConfl = r.confl; continue; }
          if (r.lit !== -1 && opts.laDecide !== false && this.trailLim.length <= (opts.laDecideMaxLevel ?? 999) && this.assigns[r.lit >> 1] === UNDEF) decLit = r.lit;
          if (this.conflicts >= maxConflicts) return 'budget';
          if (opts.maxProps && this.propagations >= opts.maxProps) return 'budget';
        }
        if (decLit !== -1) {
          this.decisions++;
          this.trailLim.push(this.trail.length);
          this.enqueue(decLit);
          continue;
        }
        let v = this.pickVar();
        if (v === -1) {
          if (this.trail.length >= this.nVars) return 'sat';
          for (let i = 0; i < this.nVars; i++) if (this.assigns[i] === UNDEF) { v = i; break; }
          if (v === -1) return 'sat';
        }
        this.decisions++;
        this.trailLim.push(this.trail.length);
        this.enqueue(lit(v, this.phase[v] !== 1));
      }
    }
  }
}

function makeCDCLFor(P, opts = {}) {
  const { cnf, cellVar } = buildCNF(P);
  const initPhase = new Int8Array(cnf.nVars);
  const rm = [], cm = [];
  for (let y = 0; y < P.H; y++) rm.push(lineMarginals(P.W, P.rows[y]));
  for (let x = 0; x < P.W; x++) cm.push(lineMarginals(P.H, P.cols[x]));
  for (let y = 0; y < P.H; y++) for (let x = 0; x < P.W; x++) {
    initPhase[cellVar[y * P.W + x]] = (rm[y][x] + cm[x][y]) >= 1 ? 1 : 0;
  }
  const rowCnt = P.rows.map((c) => countPlacements(P.W, c));
  const colCnt = P.cols.map((c) => countPlacements(P.H, c));
  const tight = new Float64Array(P.W * P.H);
  for (let y = 0; y < P.H; y++) for (let x = 0; x < P.W; x++) tight[y * P.W + x] = Math.min(rowCnt[y], colCnt[x]);
  const probeOrder = Array.from(cellVar).sort((a, b) => tight[a] - tight[b] || a - b);
  const cdOpts = { initPhase, cellVars: cellVar, probeOrder, keepLbd: opts.keepLbd };
  const cd = new CDCL(cnf, cdOpts);
  try { if (cnf.data.buffer.transfer) cnf.data.buffer.transfer(0); } catch {}
  return { cd, cellVar };
}

const CFG = {
  A: { probe: true },
  N: { probe: true, laProbe: true, laDecide: false },
  L4: { probe: true, laProbe: true, laDecideMaxLevel: 4 },
  B: { probe: true, laProbe: true },
  C: { probe: true, probeEvery: 4000, reduceEvery: 4000, keepLbd: 4 },
  D: { probe: true, laProbe: true, vivify: true },
};
const ATTEMPT_TAIL = [
  { cfg: 'A', conflicts: 40000 },
  { cfg: 'N', conflicts: 45000 },
  { cfg: 'L4', conflicts: 60000 },
  { cfg: 'B', conflicts: 70000 },
  { cfg: 'C', conflicts: 45000 },
  { cfg: 'D', conflicts: 70000 },
  { cfg: 'A', conflicts: 90000 },
  { cfg: 'L4', conflicts: 100000 },
];
const PROP_BUDGET = 84000000;
const PER_BIG_PROPS = 78000000;
const V1_TOTAL_BUDGET = 2200000;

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
  // SAT probe phase: order bigs by trail length, pick first config by decisions/conflict
  const bigState = new Map();
  for (const { id, P } of bigs) {
    const { cd, cellVar } = makeCDCLFor(P, CFG.A);
    const r = cd.search(1500, { ...CFG.A, probeBudget: 800000 });
    satProps += cd.propagations;
    const st = {
      pool: { data: new Int32Array(1 << 16), len: 0, count: 0, keys: new Set() },
      props: cd.propagations, confs: cd.conflicts,
      trail: cd.trail.length, decPerConf: cd.decisions / Math.max(1, cd.conflicts),
      solved: false, grid: null,
    };
    if (r === 'sat') {
      st.grid = new Int8Array(P.W * P.H);
      for (let i = 0; i < P.W * P.H; i++) st.grid[i] = cd.assigns[cellVar[i]] === 1 ? 1 : 2;
      st.solved = verifyGrid(P, st.grid);
    }
    cd.dispose();
    bigState.set(id, st);
  }
  const bigOrder = [...bigs].sort((a, b) => bigState.get(a.id).trail - bigState.get(b.id).trail || (a.id < b.id ? -1 : 1));
  for (const { id } of bigOrder) {
    const st = bigState.get(id);
    const first = st.decPerConf >= 3.4 ? 'A' : st.decPerConf >= 2.6 ? 'N' : 'L4';
    st.attempts = [{ cfg: first, conflicts: 60000 }, ...ATTEMPT_TAIL.filter((a) => a.cfg !== first || a.conflicts > 60000)];
    st.attIdx = 0;
  }
  const ROUND_ALLOW = [48000000, Infinity];
  for (let round = 0; round < ROUND_ALLOW.length; round++) {
    if (round === 1) {
      // v1 pass on bigs still unsolved after SAT round 1 (starved bigs
      // first): v1-easy bigs are cheap wins the SAT budget never reached.
      let v1BigWork = 0;
      for (let bi = bigOrder.length - 1; bi >= 0; bi--) {
        const { id, P } = bigOrder[bi];
        const st = bigState.get(id);
        if (st.solved) continue;
        const b = Math.max(0, Math.min(220000, 500000 - v1BigWork));
        if (b <= 0) break;
        const v = solveV1(P, b);
        v1BigWork += v.work;
        if (v.solved && verifyGrid(P, v.grid)) { st.solved = true; st.grid = v.grid; }
      }
    }
    for (const { id, P } of bigOrder) {
      const st = bigState.get(id);
      if (st.solved) continue;
      const roundStart = st.props;
      while (st.attIdx < st.attempts.length) {
        const globalLeft = PROP_BUDGET - satProps;
        const bigLeft = PER_BIG_PROPS - st.props;
        const roundLeft = ROUND_ALLOW[round] - (st.props - roundStart);
        if (globalLeft <= 0 || bigLeft <= 0 || roundLeft <= 0) break;
        const att = st.attempts[st.attIdx++];
        const { cd, cellVar } = makeCDCLFor(P, CFG[att.cfg]);
        if (st.pool.count) cd.importLearnts(st.pool);
        const r = cd.search(att.conflicts, { ...CFG[att.cfg], maxProps: Math.min(globalLeft, bigLeft, roundLeft) });
        satProps += cd.propagations; st.props += cd.propagations; st.confs += cd.conflicts;
        if (r === 'sat') {
          st.grid = new Int8Array(P.W * P.H);
          for (let i = 0; i < P.W * P.H; i++) st.grid[i] = cd.assigns[cellVar[i]] === 1 ? 1 : 2;
          st.solved = verifyGrid(P, st.grid);
          cd.dispose();
          break;
        }
        cd.exportToPool(st.pool, 6);
        cd.dispose();
      }
    }
  }
  for (const { id, P } of bigOrder) {
    const st = bigState.get(id);
    results.set(id, { solved: st.solved, grid: st.grid });
  }
  // SAT fallback for v1-failed smalls with leftover budget
  for (const { id, P } of smalls) {
    if (results.get(id).solved || satProps >= PROP_BUDGET) continue;
    const { cd, cellVar } = makeCDCLFor(P, CFG.N);
    const r = cd.search(20000, { ...CFG.N, maxProps: PROP_BUDGET - satProps });
    satProps += cd.propagations;
    if (r === 'sat') {
      const grid = new Int8Array(P.W * P.H);
      for (let i = 0; i < P.W * P.H; i++) grid[i] = cd.assigns[cellVar[i]] === 1 ? 1 : 2;
      if (verifyGrid(P, grid)) results.set(id, { solved: true, grid });
    }
    cd.dispose();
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
