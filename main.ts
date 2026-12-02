// Nonogram solver: exact line DP + propagation + full probing + DFS. Cells: 0 unknown, 1 filled, 2 empty.
// Work is counted in line solves; budgets are in line solves (deterministic, no clock).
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

function verify(P, grid) {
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

// ---------- line DP ----------
function makeScratch(maxL, maxK) {
  return {
    pref: new Uint8Array((maxK + 1) * (maxL + 1)),
    suff: new Uint8Array((maxK + 1) * (maxL + 2)),
    cnt: new Float64Array((maxK + 1) * (maxL + 1)),
    ePre: new Int32Array(maxL + 1),
    fPre: new Int32Array(maxL + 1),
    canE: new Uint8Array(maxL),
    mark: new Int32Array(maxL + 1),
    sMin: new Int32Array(maxK + 1),
    sMax: new Int32Array(maxK + 1),
  };
}

// Solve one line exactly (forward/backward DP over block placements).
// Writes forced cells into out. Returns {ok, count} (count capped at COUNT_CAP, -1 if !wantCount).
function solveLine(line, clue, out, sc, wantCount) {
  const L = line.length, k = clue.length;
  const { pref, suff, cnt, ePre, fPre, canE, mark } = sc;
  let unknowns = 0;
  for (let i = 0; i < L; i++) {
    const v = line[i];
    ePre[i + 1] = ePre[i] + (v === E ? 1 : 0);
    fPre[i + 1] = fPre[i] + (v === F ? 1 : 0);
    if (v === U) unknowns++;
  }
  if (unknowns === 0) {
    // fully known: ok iff runs match clue
    let j = 0, run = 0;
    for (let i = 0; i <= L; i++) {
      if (i < L && line[i] === F) run++;
      else if (run > 0) { if (j >= k || clue[j] !== run) return { ok: false, count: 0 }; j++; run = 0; }
    }
    if (j !== k) return { ok: false, count: 0 };
    out.set(line.subarray ? line.subarray(0, L) : line);
    return { ok: true, count: 1 };
  }
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) { pref[i] = fPre[i] === 0 ? 1 : 0; if (wantCount) cnt[i] = pref[i]; }
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1], base = j * W1, pbase = (j - 1) * W1;
    for (let i = 0; i <= L; i++) {
      let ok = i > 0 && pref[base + i - 1] === 1 && line[i - 1] !== F;
      let c = ok && wantCount ? cnt[base + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && ePre[i] - ePre[s] === 0) {
        let lok, lc = 0;
        if (j === 1) { lok = pref[s] === 1; if (wantCount) lc = cnt[s]; }
        else { lok = s >= 1 && line[s - 1] !== F && pref[pbase + s - 1] === 1; if (lok && wantCount) lc = cnt[pbase + s - 1]; }
        if (lok) { ok = true; c += lc; }
      }
      pref[base + i] = ok ? 1 : 0;
      if (wantCount) cnt[base + i] = c > COUNT_CAP ? COUNT_CAP : c;
    }
  }
  if (pref[k * W1 + L] !== 1) return { ok: false, count: 0 };
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) suff[k * W2 + i] = fPre[L] - fPre[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], base = j * W2, nbase = (j + 1) * W2;
    for (let i = L; i >= 0; i--) {
      let ok = i < L && line[i] !== F && suff[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && ePre[e] - ePre[i] === 0) {
        if (j === k - 1) ok = suff[nbase + e] === 1;
        else ok = e < L && line[e] !== F && suff[nbase + e + 1] === 1;
      }
      suff[base + i] = ok ? 1 : 0;
    }
  }
  for (let c = 0; c < L; c++) {
    if (line[c] === F) { canE[c] = 0; continue; }
    let v = 0;
    for (let j = 0; j <= k; j++) if (pref[j * W1 + c] === 1 && suff[j * W2 + c + 1] === 1) { v = 1; break; }
    canE[c] = v;
  }
  // Block start bounds: leftmost/rightmost feasible placements (greedy with suff/pref checks).
  const sMin = sc.sMin, sMax = sc.sMax;
  let pos = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    let s = pos;
    for (; s + len <= L; s++) {
      if (fPre[s] - fPre[pos] !== 0) break;
      if (ePre[s + len] - ePre[s] !== 0) continue;
      const e = s + len;
      const rok = j === k - 1 ? suff[k * W2 + e] === 1 : e < L && line[e] !== F && suff[(j + 1) * W2 + e + 1] === 1;
      if (rok) break;
    }
    sMin[j] = s;
    pos = s + len + 1;
  }
  pos = L;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    let s = pos - len;
    for (; s >= 0; s--) {
      if (fPre[pos] - fPre[s + len] !== 0) break;
      if (ePre[s + len] - ePre[s] !== 0) continue;
      const lok = j === 0 ? pref[s] === 1 : s >= 1 && line[s - 1] !== F && pref[j * W1 + s - 1] === 1;
      if (lok) break;
    }
    sMax[j] = s;
    pos = s - 1;
  }
  mark.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = sMin[j]; s <= sMax[j]; s++) {
      if (ePre[s + len] - ePre[s] !== 0) continue;
      const lok = j === 0 ? pref[s] === 1 : s >= 1 && line[s - 1] !== F && pref[j * W1 + s - 1] === 1;
      if (!lok) continue;
      const e = s + len;
      const rok = j === k - 1 ? suff[k * W2 + e] === 1 : e < L && line[e] !== F && suff[(j + 1) * W2 + e + 1] === 1;
      if (!rok) continue;
      mark[s]++; mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += mark[c];
    const f = run > 0, e = canE[c] === 1;
    if (!f && !e) return { ok: false, count: 0 };
    out[c] = f && e ? U : f ? F : E;
  }
  return { ok: true, count: wantCount ? cnt[k * W1 + L] : -1 };
}

// Enumerate placements of a line (full F/E assignments consistent with line states), up to cap.
function enumeratePlacements(line, clue, sc, cap) {
  const L = line.length, k = clue.length;
  const { pref, suff, ePre, fPre } = sc;
  for (let i = 0; i < L; i++) {
    ePre[i + 1] = ePre[i] + (line[i] === E ? 1 : 0);
    fPre[i + 1] = fPre[i] + (line[i] === F ? 1 : 0);
  }
  const noE = (a, b) => ePre[b] - ePre[a] === 0;
  const noF = (a, b) => fPre[b] - fPre[a] === 0;
  const W1 = L + 1, W2 = L + 2;
  for (let i = 0; i <= L; i++) pref[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1], base = j * W1, pbase = (j - 1) * W1;
    for (let i = 0; i <= L; i++) {
      let ok = i > 0 && pref[base + i - 1] === 1 && line[i - 1] !== F;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) {
        ok = j === 1 ? pref[s] === 1 : s >= 1 && line[s - 1] !== F && pref[pbase + s - 1] === 1;
      }
      pref[base + i] = ok ? 1 : 0;
    }
  }
  if (pref[k * W1 + L] !== 1) return [];
  for (let i = 0; i <= L; i++) suff[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], base = j * W2, nbase = (j + 1) * W2;
    for (let i = L; i >= 0; i--) {
      let ok = i < L && line[i] !== F && suff[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        ok = j === k - 1 ? suff[nbase + e] === 1 : e < L && line[e] !== F && suff[nbase + e + 1] === 1;
      }
      suff[base + i] = ok ? 1 : 0;
    }
  }
  const out = [];
  const cur = new Int8Array(L).fill(E);
  const rec = (j, from) => {
    if (out.length >= cap) return;
    if (j === k) {
      if (from >= L || noF(from, L)) out.push(cur.slice());
      return;
    }
    const len = clue[j];
    for (let s = from; s + len <= L; s++) {
      if (!noF(from, s)) break;
      if (!noE(s, s + len)) continue;
      const e = s + len;
      const rok = j === k - 1 ? suff[k * W2 + e] === 1 : e < L && line[e] !== F && suff[(j + 1) * W2 + e + 1] === 1;
      if (!rok) continue;
      cur.fill(F, s, e);
      rec(j + 1, e + 1);
      cur.fill(E, s, e);
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}

// ---------- solver state ----------
function makeState(P) {
  const maxL = Math.max(P.W, P.H);
  let maxK = 0;
  for (const c of [...P.rows, ...P.cols]) maxK = Math.max(maxK, c.length);
  return {
    sc: makeScratch(maxL, maxK),
    rowBuf: new Int8Array(P.W), rowOut: new Int8Array(P.W),
    colBuf: new Int8Array(P.H), colOut: new Int8Array(P.H),
    rd: new Uint8Array(P.H), cd: new Uint8Array(P.W),
    chR: new Uint8Array(P.H), chC: new Uint8Array(P.W),
    changedCells: [],
    rowCnt: new Float64Array(P.H).fill(COUNT_CAP), colCnt: new Float64Array(P.W).fill(COUNT_CAP),
    bufA: new Int8Array(P.W * P.H), bufB: new Int8Array(P.W * P.H),
    work: 0, nodes: 0, out: false,
    restartNodes: 0, nodeLimit: Infinity, restartAbort: false, perturb: 0,
    cache: new Map(), useCache: true, cacheHits: 0, cacheMisses: 0,
  };
}

function lineHash(line, clueId) {
  let h1 = 2166136261 ^ clueId, h2 = 424243 + clueId * 97;
  for (let i = 0; i < line.length; i++) {
    h1 = Math.imul(h1 ^ (line[i] + 1), 16777619);
    h2 = Math.imul(h2 ^ (line[i] + 7), 2654435761);
  }
  return h1 * 4294967296 + (h2 >>> 0);
}

function solveLineCached(P, line, clue, clueId, out, st, wantCount) {
  if (!st.useCache) return solveLine(line, clue, out, st.sc, wantCount);
  const key = lineHash(line, clueId);
  const hit = st.cache.get(key);
  if (hit) {
    let same = hit.line.length === line.length;
    if (same) for (let i = 0; i < line.length; i++) if (hit.line[i] !== line[i]) { same = false; break; }
    if (same) {
      st.cacheHits++;
      if (hit.ok) out.set(hit.out.subarray(0, line.length));
      if (wantCount && hit.ok && hit.count < 0) {
        const r = solveLine(line, clue, out, st.sc, true);
        hit.count = r.count;
      }
      return hit;
    }
  }
  st.cacheMisses++;
  const r = solveLine(line, clue, out, st.sc, wantCount);
  const entry = { ok: r.ok, count: r.count, out: r.ok ? out.slice() : null, line: line.slice() };
  if (st.cache.size > 300000) st.cache.clear();
  st.cache.set(key, entry);
  return entry;
}

// Refresh per-line placement counts for candidate ordering (cheap: mostly cache hits).
function refreshCounts(P, grid, st) {
  const { W, H } = P;
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) st.rowBuf[x] = grid[y * W + x];
    const r = solveLineCached(P, st.rowBuf, P.rows[y], y, st.rowOut, st, true);
    st.rowCnt[y] = r.ok ? r.count : 0;
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) st.colBuf[y] = grid[y * W + x];
    const r = solveLineCached(P, st.colBuf, P.cols[x], H + x, st.colOut, st, true);
    st.colCnt[x] = r.ok ? r.count : 0;
  }
}

// Propagate to fixpoint. initRows/initCols: arrays of line indices to start dirty, or null = all.
// Records rows/cols whose cells changed into st.chR/st.chC (reset each call).
// Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
function propagate(P, grid, st, budget, initRows, initCols) {
  const { W, H } = P;
  const { rowBuf, rowOut, colBuf, colOut, rd, cd, chR, chC } = st;
  rd.fill(0); cd.fill(0); chR.fill(0); chC.fill(0);
  st.changedCells.length = 0;
  if (initRows === null) rd.fill(1); else for (const y of initRows) rd[y] = 1;
  if (initCols === null) cd.fill(1); else for (const x of initCols) cd[x] = 1;
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rd[y]) continue;
      rd[y] = 0;
      for (let x = 0; x < W; x++) rowBuf[x] = grid[y * W + x];
      if (++st.work > budget) return 'budget';
      const r = solveLineCached(P, rowBuf, P.rows[y], y, rowOut, st, false);
      if (!r.ok) return 'contradiction';
      for (let x = 0; x < W; x++) if (rowOut[x] !== rowBuf[x]) { grid[y * W + x] = rowOut[x]; cd[x] = 1; chR[y] = 1; chC[x] = 1; st.changedCells.push(y * W + x); more = true; }
    }
    for (let x = 0; x < W; x++) {
      if (!cd[x]) continue;
      cd[x] = 0;
      for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
      if (++st.work > budget) return 'budget';
      const r = solveLineCached(P, colBuf, P.cols[x], P.H + x, colOut, st, false);
      if (!r.ok) return 'contradiction';
      for (let y = 0; y < H; y++) if (colOut[y] !== colBuf[y]) { grid[y * W + x] = colOut[y]; rd[y] = 1; chR[y] = 1; chC[x] = 1; st.changedCells.push(y * W + x); more = true; }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === U) return 'stuck';
  return verify(P, grid) ? 'solved' : 'contradiction';
}

// Probing trial into a scratch buffer: copy grid, set cell, propagate from its row+col.
// Returns {status, gain, changed} — changed: cells propagation set (excluding the trial cell).
function trialInto(P, grid, cell, value, st, budget, buf) {
  buf.set(grid);
  buf[cell] = value;
  const status = propagate(P, buf, st, budget, [(cell / P.W) | 0], [cell % P.W]);
  return { status, gain: st.changedCells.length + 1, changed: st.changedCells.slice() };
}

// Candidate cells for probing: unknowns ordered by min(row placements, col placements)
// ascending (most constrained lines first). Filtered to min-count <= maxCount when finite
// (always keeping at least minCandidates), capped at maxCandidates.
function candidates(P, grid, st, maxCandidates, maxCount = Infinity) {
  const { W } = P;
  const scored = [];
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] !== U) continue;
    const x = i % W, y = (i / W) | 0;
    scored.push([Math.min(st.rowCnt[y], st.colCnt[x]), i]);
  }
  scored.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  let n = scored.length;
  if (maxCount !== Infinity) {
    n = 0;
    while (n < scored.length && scored[n][0] <= maxCount) n++;
    n = Math.max(n, Math.min(50, scored.length));
  }
  n = Math.min(n, maxCandidates);
  const out = new Array(n);
  for (let i = 0; i < n; i++) out[i] = scored[i][1];
  return out;
}

function orderByConstraint(P, grid, st, cells) {
  const { W } = P;
  cells.sort((a, b) => {
    const sa = Math.min(st.rowCnt[(a / W) | 0], st.colCnt[a % W]);
    const sb = Math.min(st.rowCnt[(b / W) | 0], st.colCnt[b % W]);
    return sa - sb || a - b;
  });
  return cells;
}

// Rows/cols where grids a and b differ.
function diffRowsCols(P, a, b) {
  const rows = new Set(), cols = new Set();
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) { rows.add((i / P.W) | 0); cols.add(i % P.W); }
  return { rows, cols };
}

// Unknown cells in the given rows/cols (re-probe queue after a change).
function cellsInRowsCols(P, grid, rows, cols) {
  const { W, H } = P;
  const out = [];
  const seen = new Uint8Array(W * H);
  const add = (i) => { if (!seen[i] && grid[i] === U) { seen[i] = 1; out.push(i); } };
  for (const y of rows) for (let x = 0; x < W; x++) add(y * W + x);
  for (const x of cols) for (let y = 0; y < H; y++) add(y * W + x);
  return out;
}

// Queue-based probing to fixpoint. opts: {prePropagated, maxCandidates, nodeBudget, seedRows, seedCols, deepProbe}.
// Candidates are line-count-guided (most constrained lines first). nodeBudget caps the
// line solves this probe call may spend; on cap it returns 'stuck' with the best branch cell so far.
// seedRows/seedCols (Sets): initial queue = unknowns in those lines only (child nodes re-probe
// only what the branch changed); null = all candidates.
// deepProbe: after fixpoint, 2-level-probe the top branch candidates.
// Returns {status, bestCell, gainF, gainE, trialF, trialE}; trial grids non-null only when
// they were computed against the final grid (safe to branch from directly).
function probe(P, grid, st, budget, opts = {}) {
  const maxCandidates = opts.maxCandidates ?? Infinity;
  const maxCount = opts.maxCount ?? Infinity;
  const nodeBudget = opts.nodeBudget ?? Infinity;
  const perturb = opts.perturb ?? 0;
  const nodeStart = st.work;
  let status;
  if (opts.prePropagated) {
    status = unknownsOf(grid) === 0 ? (verify(P, grid) ? 'solved' : 'contradiction') : 'stuck';
  } else {
    status = propagate(P, grid, st, budget, null, null);
  }
  if (status !== 'stuck') return { status, bestCell: -1, gainF: 0, gainE: 0, trialF: null, trialE: null };
  let gridVer = 0;
  let best = { cell: -1, min: -1, sum: -1, gF: 0, gE: 0, tF: null, tE: null, ver: -1 };
  const topCells = []; // near-best branch cells (for restart perturbation)

  // One queue round-set: probe cells until a round changes nothing. Returns status.
  const runQueue = (initialQueue) => {
    let queue = initialQueue;
    while (queue.length) {
      const next = new Set();
      let changed = false;
      for (const cell of queue) {
        if (grid[cell] !== U) continue;
        if (st.work > budget) return 'budget';
        if (st.work - nodeStart > nodeBudget) return 'nodebudget';
        const a = trialInto(P, grid, cell, F, st, budget, st.bufA);
        if (a.status === 'solved') { grid.set(st.bufA); return 'solved'; }
        if (a.status === 'budget') return 'budget';
        const b = trialInto(P, grid, cell, E, st, budget, st.bufB);
        if (b.status === 'budget') return 'budget';
        if (b.status === 'solved' && a.status === 'contradiction') { grid.set(st.bufB); return 'solved'; }
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        if (a.status === 'contradiction' || b.status === 'contradiction') {
          const adopt = a.status === 'contradiction' ? st.bufB : st.bufA;
          const { rows, cols } = diffRowsCols(P, grid, adopt);
          grid.set(adopt);
          gridVer++; changed = true;
          for (const i of cellsInRowsCols(P, grid, rows, cols)) next.add(i);
          continue;
        }
        const mn = Math.min(a.gain, b.gain), sm = a.gain + b.gain;
        if (mn > best.min || (mn === best.min && sm > best.sum)) {
          best = { cell, min: mn, sum: sm, gF: a.gain, gE: b.gain, tF: st.bufA.slice(), tE: st.bufB.slice(), ver: gridVer };
        }
        topCells.push({ cell, min: mn, sum: sm, gF: a.gain, gE: b.gain, ver: gridVer });
        topCells.sort((x, y) => y.min - x.min || y.sum - x.sum || x.cell - y.cell);
        if (topCells.length > 8) topCells.length = 8;
        const mRows = new Set(), mCols = new Set();
        const tryMerge = (i) => {
          if (grid[i] === U && st.bufA[i] !== U && st.bufA[i] === st.bufB[i]) {
            grid[i] = st.bufA[i]; mRows.add((i / P.W) | 0); mCols.add(i % P.W);
          }
        };
        for (const i of a.changed) tryMerge(i);
        for (const i of b.changed) tryMerge(i);
        if (mRows.size) {
          gridVer++; changed = true;
          const s = propagate(P, grid, st, budget, null, null);
          if (s !== 'stuck') return s;
          for (let y = 0; y < P.H; y++) if (st.chR[y]) mRows.add(y);
          for (let x = 0; x < P.W; x++) if (st.chC[x]) mCols.add(x);
          for (const i of cellsInRowsCols(P, grid, mRows, mCols)) next.add(i);
        }
      }
      if (!changed) return 'stuck';
      refreshCounts(P, grid, st);
      queue = orderByConstraint(P, grid, st, [...next].filter((i) => grid[i] === U)).slice(0, maxCandidates);
    }
    return 'stuck';
  };

  refreshCounts(P, grid, st);
  let initial;
  if (opts.seedRows) {
    initial = orderByConstraint(P, grid, st, cellsInRowsCols(P, grid, opts.seedRows, opts.seedCols)).slice(0, maxCandidates);
  } else {
    initial = candidates(P, grid, st, maxCandidates, maxCount);
  }
  status = runQueue(initial);
  if (status === 'nodebudget') return { status: 'stuck', bestCell: best.cell, gainF: best.gF, gainE: best.gE, trialF: null, trialE: null };
  if (status !== 'stuck') return { status, bestCell: best.cell, gainF: best.gF, gainE: best.gE, trialF: null, trialE: null };

  if (perturb > 0 && best.cell >= 0 && best.ver === gridVer) {
    const pool = topCells.filter((t) => t.ver === gridVer && t.min >= 0.85 * best.min);
    if (pool.length > 1) {
      const h = (Math.imul(perturb + 1, 2654435761) ^ Math.imul(best.cell + 1, 40503)) >>> 0;
      const pick = pool[h % pool.length];
      if (pick.cell !== best.cell) {
        const a = trialInto(P, grid, pick.cell, F, st, budget, st.bufA);
        const b = trialInto(P, grid, pick.cell, E, st, budget, st.bufB);
        if (a.status === 'stuck' && b.status === 'stuck') {
          best = { cell: pick.cell, min: pick.min, sum: pick.sum, gF: a.gain, gE: b.gain, tF: st.bufA.slice(), tE: st.bufB.slice(), ver: gridVer };
        }
      }
    }
  }

  if (opts.deepProbe) {
    for (let round = 0; round < 3; round++) {
      if (best.cell < 0 || best.ver !== gridVer) break;
      if (st.work > budget) return { status: 'budget', bestCell: best.cell, gainF: best.gF, gainE: best.gE, trialF: null, trialE: null };
      if (st.work - nodeStart > nodeBudget) break;
      const cell = best.cell;
      const seedF = diffRowsCols(P, grid, best.tF);
      const seedE = diffRowsCols(P, grid, best.tE);
      const gF = best.tF.slice(), gE = best.tE.slice();
      const rF = probe(P, gF, st, budget, { prePropagated: true, maxCandidates: 150, nodeBudget: 25000, seedRows: seedF.rows, seedCols: seedF.cols });
      if (rF.status === 'budget') return { status: 'budget', bestCell: cell, gainF: best.gF, gainE: best.gE, trialF: null, trialE: null };
      if (rF.status === 'solved') { grid.set(gF); return { status: 'solved', bestCell: cell, gainF: 0, gainE: 0, trialF: null, trialE: null }; }
      const rE = probe(P, gE, st, budget, { prePropagated: true, maxCandidates: 150, nodeBudget: 25000, seedRows: seedE.rows, seedCols: seedE.cols });
      if (rE.status === 'budget') return { status: 'budget', bestCell: cell, gainF: best.gF, gainE: best.gE, trialF: null, trialE: null };
      if (rE.status === 'solved' && rF.status === 'contradiction') { grid.set(gE); return { status: 'solved', bestCell: cell, gainF: 0, gainE: 0, trialF: null, trialE: null }; }
      if (rF.status === 'contradiction' && rE.status === 'contradiction') return { status: 'contradiction', bestCell: cell, gainF: 0, gainE: 0, trialF: null, trialE: null };
      let changed = false;
      if (rF.status === 'contradiction' || rE.status === 'contradiction') {
        const adopt = rF.status === 'contradiction' ? gE : gF;
        const { rows, cols } = diffRowsCols(P, grid, adopt);
        grid.set(adopt);
        gridVer++; changed = true;
        status = runQueue(orderByConstraint(P, grid, st, cellsInRowsCols(P, grid, rows, cols)).slice(0, maxCandidates));
      } else {
        // both stuck: merge deep agreements
        const mRows = new Set(), mCols = new Set();
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === U && gF[i] !== U && gF[i] === gE[i]) { grid[i] = gF[i]; mRows.add((i / P.W) | 0); mCols.add(i % P.W); }
        }
        if (mRows.size) {
          gridVer++; changed = true;
          const s = propagate(P, grid, st, budget, null, null);
          if (s !== 'stuck') return { status: s, bestCell: cell, gainF: best.gF, gainE: best.gE, trialF: null, trialE: null };
          for (let y = 0; y < P.H; y++) if (st.chR[y]) mRows.add(y);
          for (let x = 0; x < P.W; x++) if (st.chC[x]) mCols.add(x);
          status = runQueue(orderByConstraint(P, grid, st, cellsInRowsCols(P, grid, mRows, mCols)).slice(0, maxCandidates));
        } else {
          // no merge: deep gains refine the branch choice
          let dGF = 0, dGE = 0;
          for (let i = 0; i < grid.length; i++) { if (grid[i] === U && gF[i] !== U) dGF++; if (grid[i] === U && gE[i] !== U) dGE++; }
          best = { cell, min: Math.min(dGF, dGE), sum: dGF + dGE, gF: dGF, gE: dGE, tF: gF, tE: gE, ver: gridVer };
        }
      }
      if (status === 'nodebudget') return { status: 'stuck', bestCell: best.cell, gainF: best.gF, gainE: best.gE, trialF: null, trialE: null };
      if (status !== 'stuck') return { status, bestCell: best.cell, gainF: best.gF, gainE: best.gE, trialF: null, trialE: null };
      if (!changed) break;
    }
  }
  const valid = best.ver === gridVer;
  return { status: 'stuck', bestCell: best.cell, gainF: best.gF, gainE: best.gE, trialF: valid ? best.tF : null, trialE: valid ? best.tE : null, topCells: topCells.filter((t) => t.ver === gridVer) };
}

// Find line (row or col) with fewest placements (2..cap). Returns {isRow, idx, count} | {contradiction} | null.
function bestLine(P, grid, st, cap) {
  const { W, H } = P;
  let best = null;
  const line = new Int8Array(Math.max(W, H));
  for (let y = 0; y < H; y++) {
    let u = 0;
    for (let x = 0; x < W; x++) { line[x] = grid[y * W + x]; if (line[x] === U) u++; }
    if (u === 0) continue;
    const r = solveLineCached(P, line.subarray(0, W), P.rows[y], y, st.rowOut, st, true);
    if (!r.ok) return { contradiction: true };
    if (r.count >= 2 && r.count <= cap && (!best || r.count < best.count)) best = { isRow: true, idx: y, count: r.count };
  }
  for (let x = 0; x < W; x++) {
    let u = 0;
    for (let y = 0; y < H; y++) { line[y] = grid[y * W + x]; if (line[y] === U) u++; }
    if (u === 0) continue;
    const r = solveLineCached(P, line.subarray(0, H), P.cols[x], H + x, st.colOut, st, true);
    if (!r.ok) return { contradiction: true };
    if (r.count >= 2 && r.count <= cap && (!best || r.count < best.count)) best = { isRow: false, idx: x, count: r.count };
  }
  return best;
}

// DFS. cfg: {mode:'cell'|'line', probeDepth, deepMaxCandidates, deepNodeBudget, lineCap, deepProbeDepth}
// Probing is full above probeDepth, capped below it; deep probing (2-level) above deepProbeDepth.
// seed: {rows, cols} lines changed by the branch (child re-probes only those), or null.
// Returns solved grid or null.
function dfs(P, grid, st, budget, cfg, depth, prePropagated, seed, pr0 = null) {
  if (st.out || st.restartAbort) return null;
  st.nodes++; st.restartNodes++;
  if (st.restartNodes > st.nodeLimit) { st.restartAbort = true; return null; }
  const deep = depth >= cfg.probeDepth;
  const pr = pr0 ?? probe(P, grid, st, budget, {
    prePropagated,
    maxCandidates: deep ? cfg.deepMaxCandidates : Infinity,
    maxCount: cfg.maxCount,
    nodeBudget: deep ? cfg.deepNodeBudget : Infinity,
    seedRows: seed ? seed.rows : null,
    seedCols: seed ? seed.cols : null,
    deepProbe: depth < cfg.deepProbeDepth,
    perturb: st.perturb,
  });
  if (pr.status === 'solved') return grid;
  if (pr.status === 'contradiction') return null;
  if (pr.status === 'budget' || st.work > budget) { st.out = true; return null; }

  if (cfg.mode === 'line' || cfg.hybridLineCap > 0) {
    const bl = bestLine(P, grid, st, cfg.mode === 'line' ? cfg.lineCap : cfg.hybridLineCap);
    if (bl && bl.contradiction) return null;
    if (bl) {
      const { W, H } = P;
      const len = bl.isRow ? W : H;
      const line = new Int8Array(len);
      if (bl.isRow) for (let x = 0; x < W; x++) line[x] = grid[bl.idx * W + x];
      else for (let y = 0; y < H; y++) line[y] = grid[y * W + bl.idx];
      const placements = enumeratePlacements(line, bl.isRow ? P.rows[bl.idx] : P.cols[bl.idx], st.sc, cfg.mode === 'line' ? cfg.lineCap : cfg.hybridLineCap);
      const children = [];
      for (const pl of placements) {
        if (st.work > budget) { st.out = true; return null; }
        const g = grid.slice();
        let initR, initC;
        if (bl.isRow) { for (let x = 0; x < W; x++) g[bl.idx * W + x] = pl[x]; initR = [bl.idx]; initC = Array.from({ length: W }, (_, x) => x); }
        else { for (let y = 0; y < H; y++) g[y * W + bl.idx] = pl[y]; initC = [bl.idx]; initR = Array.from({ length: H }, (_, y) => y); }
        const s = propagate(P, g, st, budget, initR, initC);
        if (s === 'solved') return g;
        if (s === 'budget') { st.out = true; return null; }
        if (s !== 'contradiction') children.push({ g, u: unknownsOf(g), key: pl.join(','), seed: diffRowsCols(P, grid, g) });
      }
      children.sort((a, b) => a.u - b.u || (a.key < b.key ? -1 : 1));
      for (const ch of children) {
        const r = dfs(P, ch.g, st, budget, cfg, depth + 1, true, cfg.seedChildren ? ch.seed : null);
        if (r) return r;
        if (st.out || st.restartAbort) return null;
      }
      return null;
    }
    // fall through to cell branching
  }

  // cell branching
  let cell = pr.bestCell;
  let gF = pr.gainF, gE = pr.gainE;
  let tF = pr.trialF, tE = pr.trialE;

  // Strong branching: evaluate top candidate cells with bounded child probes, pick maximin.
  if (cfg.strongBranch && depth < cfg.sbDepth && pr.topCells && pr.topCells.length > 1 && cell >= 0) {
    const baseU = unknownsOf(grid);
    let chosen = null;
    for (const t of pr.topCells.slice(0, 3)) {
      if (grid[t.cell] !== U) continue;
      const a = trialInto(P, grid, t.cell, F, st, budget, st.bufA);
      if (a.status === 'budget') { st.out = true; return null; }
      if (a.status === 'solved') return st.bufA.slice();
      const b = trialInto(P, grid, t.cell, E, st, budget, st.bufB);
      if (b.status === 'budget') { st.out = true; return null; }
      if (b.status === 'solved' && a.status === 'contradiction') return st.bufB.slice();
      if (a.status === 'contradiction' && b.status === 'contradiction') return null;
      // slice trial grids NOW: probe() below reuses st.bufA/st.bufB internally
      const tFg = a.status === 'contradiction' ? null : st.bufA.slice();
      const tEg = b.status === 'contradiction' ? null : st.bufB.slice();
      let cF = null, cE = null, dF = -1, dE = -1;
      if (tFg) {
        cF = tFg;
        const seed = diffRowsCols(P, grid, cF);
        const r = probe(P, cF, st, budget, { prePropagated: true, maxCandidates: 120, nodeBudget: 8000, seedRows: seed.rows, seedCols: seed.cols });
        if (r.status === 'budget') { st.out = true; return null; }
        if (r.status === 'solved') return cF;
        if (r.status === 'contradiction') { dF = -2; cF = null; }
        else dF = baseU - unknownsOf(cF);
      } else dF = -2;
      if (tEg) {
        cE = tEg;
        const seed = diffRowsCols(P, grid, cE);
        const r = probe(P, cE, st, budget, { prePropagated: true, maxCandidates: 120, nodeBudget: 8000, seedRows: seed.rows, seedCols: seed.cols });
        if (r.status === 'budget') { st.out = true; return null; }
        if (r.status === 'solved') return cE;
        if (r.status === 'contradiction') { dE = -2; cE = null; }
        else dE = baseU - unknownsOf(cE);
      } else dE = -2;
      if (dF === -2 && dE === -2) return null;
      const score = dF === -2 || dE === -2 ? Infinity : Math.min(dF, dE);
      const sum = (dF < 0 ? 0 : dF) + (dE < 0 ? 0 : dE);
      if (!chosen || score > chosen.score || (score === chosen.score && sum > chosen.sum)) {
        chosen = { cell: t.cell, cF, cE, dF, dE, score, sum };
      }
      if (score === Infinity) break;
    }
    if (chosen) {
      cell = chosen.cell;
      tF = chosen.cF; tE = chosen.cE;
      gF = chosen.dF < 0 ? 0 : chosen.dF;
      gE = chosen.dE < 0 ? 0 : chosen.dE;
      if (chosen.dF === -2) { // F impossible: only E child
        const r = dfs(P, tE, st, budget, cfg, depth + 1, true, cfg.seedChildren ? diffRowsCols(P, grid, tE) : null);
        return r;
      }
      if (chosen.dE === -2) {
        const r = dfs(P, tF, st, budget, cfg, depth + 1, true, cfg.seedChildren ? diffRowsCols(P, grid, tF) : null);
        return r;
      }
    }
  }

  if (cell < 0 || grid[cell] !== U) {
    const { W, H } = P;
    const rowU = new Int32Array(H), colU = new Int32Array(W);
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (grid[y * W + x] === U) { rowU[y]++; colU[x]++; }
    let bs = Infinity;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== U) continue;
      const s = rowU[(i / W) | 0] + colU[i % W];
      if (s < bs) { bs = s; cell = i; }
    }
    gF = 1; gE = 0; tF = null; tE = null;
  }
  let order = gF >= gE ? [F, E] : [E, F];
  if (st.perturb > 0 && ((Math.imul(cell + 1, 2654435761) ^ Math.imul(st.perturb, 40503)) >>> 0) % 3 === 0) order = [order[1], order[0]];
  for (const v of order) {
    let g, childSeed;
    if (v === F && tF) { g = tF; childSeed = diffRowsCols(P, grid, g); }
    else if (v === E && tE) { g = tE; childSeed = diffRowsCols(P, grid, g); }
    else {
      g = grid.slice(); g[cell] = v;
      const s = propagate(P, g, st, budget, [(cell / P.W) | 0], [cell % P.W]);
      if (s === 'solved') return g;
      if (s === 'budget') { st.out = true; return null; }
      if (s === 'contradiction') continue;
      childSeed = diffRowsCols(P, grid, g);
    }
    const r = dfs(P, g, st, budget, cfg, depth + 1, true, cfg.seedChildren ? childSeed : null);
    if (r) return r;
    if (st.out || st.restartAbort) return null;
  }
  return null;
}

// Luby sequence for restart node limits.
function luby(i) {
  let k = 1;
  while ((1 << k) - 1 < i) k++;
  if (i === (1 << k) - 1) return 1 << (k - 1);
  return luby(i - (1 << (k - 1)) + 1);
}

// Solve one instance within a line-solve budget.
// opts: {mode, useCache, probeDepth, deepMaxCandidates, deepNodeBudget, lineCap, deepProbeDepth,
//        maxCount, restartBaseNodes (0 = no restarts), seedChildren}
// Returns {solved, grid, work, nodes, partial, cacheHits, cacheMisses, restarts}
function solveInstance(P, budget, opts = {}) {
  const cfg = {
    mode: opts.mode ?? 'cell',
    probeDepth: opts.probeDepth ?? 999,
    deepMaxCandidates: opts.deepMaxCandidates ?? 200,
    deepNodeBudget: opts.deepNodeBudget ?? 100000,
    lineCap: opts.lineCap ?? 48,
    deepProbeDepth: opts.deepProbeDepth ?? 0,
    maxCount: opts.maxCount ?? Infinity,
    seedChildren: opts.seedChildren ?? false,
    hybridLineCap: opts.hybridLineCap ?? 0,
    strongBranch: opts.strongBranch ?? false,
    sbDepth: opts.sbDepth ?? 3,
  };
  const restartBase = opts.restartBaseNodes ?? 0;
  const st = makeState(P);
  st.useCache = opts.useCache ?? true;
  const stats = () => ({ work: st.work, nodes: st.nodes, cacheHits: st.cacheHits, cacheMisses: st.cacheMisses });
  let partial = null;
  for (let restart = 0; ; restart++) {
    st.perturb = restart;
    st.restartNodes = 0;
    st.restartAbort = false;
    st.nodeLimit = restartBase > 0 ? luby(restart + 1) * restartBase : Infinity;
    const rootGrid = new Int8Array(P.W * P.H);
    const pr = probe(P, rootGrid, st, budget, { deepProbe: cfg.deepProbeDepth > 0, maxCount: cfg.maxCount, perturb: restart });
    if (restart === 0) partial = rootGrid.slice();
    if (pr.status === 'solved') return { solved: true, grid: rootGrid, partial: rootGrid, restarts: restart, ...stats() };
    if (pr.status !== 'stuck') return { solved: false, grid: partial, partial, restarts: restart, ...stats() };
    const sol = dfs(P, rootGrid, st, budget, cfg, 0, true, null, pr);
    if (sol && verify(P, sol)) return { solved: true, grid: sol, partial, restarts: restart, ...stats() };
    if (st.out || st.work > budget) return { solved: false, grid: partial, partial, restarts: restart, ...stats() };
    if (!st.restartAbort) return { solved: false, grid: partial, partial, restarts: restart, ...stats() }; // tree exhausted
  }
}

// ===== I/O + budget allocation =====
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR || '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const IDS = ['i001', 'i002', 'i003', 'i004', 'i005', 'i006', 'i007', 'i008', 'i009', 'i010'];
const SOLVER_OPTS = { mode: 'cell', strongBranch: true, sbDepth: 3 };
// Total line-solve budget across all instances (calibrated so the full run stays well under the limit).
const TOTAL_BUDGET = 4200000;
const K1 = 12;

function unknownsOfGrid(g) { let n = 0; for (const c of g) if (c === 0) n++; return n; }

function main() {
  const jobs = [];
  for (const id of IDS) {
    let P = null;
    try { P = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8')); } catch { P = null; }
    jobs.push({ id, P, area: P ? P.W * P.H : 0, solved: false, grid: null, unknowns: 0, tried: 0 });
  }
  const order = jobs.filter((j) => j.P).sort((a, b) => a.area - b.area || (a.id < b.id ? -1 : 1));
  let spent = 0;
  const attempt = (j, b) => {
    try {
      const r = solveInstance(j.P, b, SOLVER_OPTS);
      spent += r.work;
      j.tried = b;
      j.unknowns = unknownsOfGrid(r.grid);
      if (r.solved) { j.solved = true; j.grid = r.grid; }
      else if (!j.grid) j.grid = r.grid;
    } catch { if (!j.grid) j.grid = new Int8Array(j.P.W * j.P.H); j.unknowns = j.area; }
  };
  // Pass 1: lean per-instance budget, small instances first.
  for (const j of order) {
    const b = Math.min(Math.max(20000, j.area * K1), TOTAL_BUDGET - spent);
    if (b <= 0) break;
    attempt(j, b);
  }
  const byHardness = (a, b) => a.unknowns - b.unknowns || a.area - b.area || (a.id < b.id ? -1 : 1);
  // Pass 2: sequential concentrated budgets, most-resolved (likely easiest) first.
  let unsolved = order.filter((j) => !j.solved).sort(byHardness);
  for (let i = 0; i < unsolved.length; i++) {
    const remain = TOTAL_BUDGET - spent;
    if (remain <= 0) break;
    const b = i === unsolved.length - 1 ? remain : Math.min(remain, Math.max(Math.floor(remain * 0.6), 300000));
    attempt(unsolved[i], b);
  }
  // Pass 3: leftover budget -> bigger fresh shots for still-unsolved.
  unsolved = order.filter((j) => !j.solved).sort(byHardness);
  for (const j of unsolved) {
    const remain = TOTAL_BUDGET - spent;
    if (remain <= 100000 || remain <= j.tried) continue;
    attempt(j, remain);
  }
  for (const j of jobs) {
    const outDir = join(OUTPUT_DIR, j.id);
    mkdirSync(outDir, { recursive: true });
    const text = j.P ? gridText(j.P, j.grid ?? new Int8Array(j.P.W * j.P.H)) : '.\n';
    writeFileSync(join(outDir, 'solution.txt'), text);
  }
}

main();
