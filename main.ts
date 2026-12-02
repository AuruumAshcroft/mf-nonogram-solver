// Nonogram solver for make.fun nonogram-solver-01.
//
// Single file, dependency-free, plain JavaScript syntax so it runs under
// Node 22 type-stripping as `node main.ts`.
//
// Pipeline (measured on the practice set and two fresh draws):
//   1. exact line solving (forward/backward DP) to a fixed point, with
//      dirty row/column tracking so only changed lines are re-solved;
//   2. small puzzles (<=32 a side): depth-first search, branching on the
//      first unknown cell of the shortest line, FILLED first;
//   3. medium puzzles (33..55 a side): full single-cell probing at the
//      root (budgeted by line solves), then DFS on the probed grid;
//   4. unsolved mediums: a bounded min-conflicts search over row
//      placements as a lottery ticket (rows always satisfy their clue;
//      energy = sum over columns of the min Hamming distance to the
//      column clue);
//   5. large puzzles (>=56 a side): only a small bounded DFS attempt —
//      probing was measured to determine well under 1% of cells there.
//
// Every puzzle always gets a valid-format answer (unsolved ones write the
// line-solved partial grid with unknown cells as `.`). All budgets are
// counted in work (line solves / search nodes / local-search steps), never
// in wall-clock time, so two runs are byte-identical. No clock reads, no
// randomness (fixed-seed PRNG only), no network, no reads outside the
// input dir. Node built-ins only.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// 0. Cell values, environment, deterministic PRNG.
// ---------------------------------------------------------------------------

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Fixed-seed PRNG (xorshift32). Deterministic; the only source of variation.
function makeRng(seed) {
  let s = seed >>> 0 || 1;
  return function () {
    s ^= s << 13;
    s ^= s >>> 17;
    s ^= s << 5;
    s >>>= 0;
    return s / 4294967296;
  };
}

// ---------------------------------------------------------------------------
// 1. Exact line solver.
//
// solveLine(line, clue, out): writes into `out` the cells every placement of
// the clue consistent with `line` agrees on (FILLED / EMPTY / UNKNOWN), and
// answers true; answers false when no placement fits (contradiction).
//
// Forward DP: fwd[j][i] = blocks 0..j-1 fit in [0, i). Backward DP:
// bwd[j][i] = blocks j..k-1 fit in [i, L). A cell is empty-able when some
// split (j blocks before it, the rest after it) fits; it is fillable when
// some block covers it. Scratch buffers are allocated once for the largest
// line and reused.
// ---------------------------------------------------------------------------
function makeLineSolver(maxL, maxK) {
  const W1 = maxL + 1;
  const W2 = maxL + 2;
  const fwd = new Uint8Array((maxK + 1) * W1);
  const bwd = new Uint8Array((maxK + 1) * W2);
  const emptyPrefix = new Int32Array(maxL + 1);
  const filledPrefix = new Int32Array(maxL + 1);
  const canEmpty = new Uint8Array(maxL);
  const fillMark = new Int32Array(maxL + 1);

  return function solveLine(line, clue, out) {
    const L = line.length;
    const k = clue.length;
    const w1 = L + 1;
    const w2 = L + 2;
    // Boundary entries the recurrences read but never write (a fresh array
    // would hold 0 here; the reused scratch must be reset explicitly):
    // fwd[j][0] = 0 (j blocks cannot fit in an empty prefix) and
    // bwd[j][L] = 0 for j < k (blocks cannot fit in an empty suffix).
    for (let j = 1; j <= k; j++) fwd[j * w1] = 0;
    for (let j = 0; j < k; j++) bwd[j * w2 + L] = 0;
    for (let i = 0; i < L; i++) {
      emptyPrefix[i + 1] = emptyPrefix[i] + (line[i] === EMPTY ? 1 : 0);
      filledPrefix[i + 1] = filledPrefix[i] + (line[i] === FILLED ? 1 : 0);
    }
    const hasNoEmpty = (a, b) => emptyPrefix[b] - emptyPrefix[a] === 0;
    const hasNoFilled = (a, b) => filledPrefix[b] - filledPrefix[a] === 0;
    for (let i = 0; i <= L; i++) fwd[i] = hasNoFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * w1;
      const prev = (j - 1) * w1;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        if (!ok) {
          const s = i - len;
          if (s >= 0 && hasNoEmpty(s, i)) {
            if (j === 1) ok = fwd[s] === 1;
            else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
          }
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * w1 + L] !== 1) return false;
    for (let i = 0; i <= L; i++) bwd[k * w2 + i] = hasNoFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * w2;
      const next = (j + 1) * w2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        if (!ok) {
          const e = i + len;
          if (e <= L && hasNoEmpty(i, e)) {
            if (j === k - 1) ok = bwd[k * w2 + e] === 1;
            else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
          }
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }
    // A cell can stay empty iff some split of the clue fits around it.
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) {
        canEmpty[c] = 0;
        continue;
      }
      let ce = 0;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * w1 + c] === 1 && bwd[j * w2 + c + 1] === 1) {
          ce = 1;
          break;
        }
      }
      canEmpty[c] = ce;
    }
    // Difference array: every feasible placement of every block votes for
    // the cells it covers, so a cell is fillable iff its running total > 0.
    for (let i = 0; i <= L; i++) fillMark[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!hasNoEmpty(s, s + len)) continue;
        let left;
        if (j === 0) left = fwd[s] === 1;
        else left = s >= 1 && line[s - 1] !== FILLED && fwd[j * w1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        let right;
        if (j === k - 1) right = bwd[k * w2 + e] === 1;
        else right = e < L && line[e] !== FILLED && bwd[(j + 1) * w2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  };
}

// ---------------------------------------------------------------------------
// 2. Propagation to a fixed point with dirty row/column tracking.
//
// puzzle: {width, height, rows, cols}. grid is changed in place.
// budget: max line solves; returns {status, work} with status
// 'solved' | 'stuck' | 'contradiction'. 'solved' only when no unknown cell
// is left and every clue is satisfied.
// ---------------------------------------------------------------------------
function makePropagator(solveLine) {
  return function lineSolve(puzzle, grid, budget, dirtyRows, dirtyCols) {
    const W = puzzle.width;
    const H = puzzle.height;
    const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
    const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
    const rowBuf = new Int8Array(W);
    const rowOut = new Int8Array(W);
    const colBuf = new Int8Array(H);
    const colOut = new Int8Array(H);
    let work = 0;

    // Solve one row; returns 'changed' | 'unchanged' | 'stuck' | 'contradiction'.
    // Marks the columns it touched dirty so the column pass re-checks them.
    function solveRow(y) {
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) return 'unchanged';
      if (++work > budget) return 'stuck';
      if (!solveLine(rowBuf, puzzle.rows[y], rowOut)) return 'contradiction';
      let changed = false;
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          changed = true;
        }
      }
      return changed ? 'changed' : 'unchanged';
    }

    // Solve one column; mirrors solveRow, marking touched rows dirty.
    function solveCol(x) {
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) return 'unchanged';
      if (++work > budget) return 'stuck';
      if (!solveLine(colBuf, puzzle.cols[x], colOut)) return 'contradiction';
      let changed = false;
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          changed = true;
        }
      }
      return changed ? 'changed' : 'unchanged';
    }

    for (let more = true; more; ) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        const r = solveRow(y);
        if (r === 'stuck') return { status: 'stuck', work };
        if (r === 'contradiction') return { status: 'contradiction', work };
        if (r === 'changed') more = true;
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        const r = solveCol(x);
        if (r === 'stuck') return { status: 'stuck', work };
        if (r === 'contradiction') return { status: 'contradiction', work };
        if (r === 'changed') more = true;
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return { status: 'stuck', work };
    return { status: verify(puzzle, grid) ? 'solved' : 'contradiction', work };
  };
}

// ---------------------------------------------------------------------------
// 3. Grid helpers: clue extraction, full verification, unknown counting.
// ---------------------------------------------------------------------------

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function verify(puzzle, grid) {
  const W = puzzle.width;
  const H = puzzle.height;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), puzzle.rows[y])) return false;
  }
  const col = new Int8Array(H);
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(lineClue(col), puzzle.cols[x])) return false;
  }
  return true;
}

function countUnknown(grid) {
  let n = 0;
  for (const c of grid) if (c === UNKNOWN) n++;
  return n;
}

// ---------------------------------------------------------------------------
// 4. Depth-first search.
//
// Line solving + branch on the first unknown cell of the shortest line,
// FILLED first. Returns the solved grid, or null when the tree is exhausted
// or the node budget runs out. Nodes are counted, never timed.
// ---------------------------------------------------------------------------

// First unknown cell of the line (row or column) with the fewest unknowns.
// Rows are scanned before columns; ties keep the earliest line found.
function pickBranchCell(puzzle, grid) {
  const W = puzzle.width;
  const H = puzzle.height;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
      // One unknown is unbeatable (and ties keep the earliest line), so
      // no later line can change the choice.
      if (bestCount === 1) return best;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
      if (bestCount === 1) return best;
    }
  }
  return best;
}

function makeDfs(lineSolve) {
  return function dfs(puzzle, startGrid, nodeBudget) {
    const W = puzzle.width;
    const H = puzzle.height;
    let nodes = 0;
    let out = false;
    // visit(grid): grid is already propagated to a fixed point by its parent
    // (or by the initial full propagation below). Branches on one cell.
    const visit = (grid) => {
      if (out) return null;
      if (++nodes > nodeBudget) {
        out = true;
        return null;
      }
      const cell = pickBranchCell(puzzle, grid);
      if (cell < 0) return verify(puzzle, grid) ? grid : null;
      for (const v of [FILLED, EMPTY]) {
        const g = grid.slice();
        g[cell] = v;
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        dr[(cell / W) | 0] = 1;
        dc[cell % W] = 1;
        const rr = lineSolve(puzzle, g, Infinity, dr, dc);
        if (rr.status === 'contradiction') continue;
        if (rr.status === 'solved') return g;
        const res = visit(g);
        if (res) return res;
        if (out) return null;
      }
      return null;
    };
    const first = startGrid.slice();
    const r0 = lineSolve(puzzle, first, Infinity);
    if (r0.status === 'contradiction') return null;
    if (r0.status === 'solved') return first;
    return visit(first);
  };
}

// ---------------------------------------------------------------------------
// 5. Probing.
//
// Line solving, then every unknown cell tried both ways. A value that
// contradicts is ruled out (the other value, with its propagation, is kept);
// cells both trials agree on are set. Repeats until a full pass moves
// nothing. Budgeted by line solves. Returns {status, work}. The grid is
// changed in place. (A trial that reaches a full solution returns it at once.)
// ---------------------------------------------------------------------------
function makeProber(lineSolve) {
  return function probe(puzzle, grid, budget) {
    const W = puzzle.width;
    const H = puzzle.height;
    let work = 0;
    let r = lineSolve(puzzle, grid, budget);
    work += r.work;
    if (r.status !== 'stuck' || work > budget) return { status: r.status, work };
    // Try one value in one cell on a copy, propagating only the lines the
    // new cell touches.
    const tryCell = (cell, value) => {
      const g = grid.slice();
      g[cell] = value;
      const dr = new Uint8Array(H);
      const dc = new Uint8Array(W);
      dr[(cell / W) | 0] = 1;
      dc[cell % W] = 1;
      const rr = lineSolve(puzzle, g, budget - work, dr, dc);
      return { grid: g, status: rr.status, work: rr.work };
    };
    for (let moved = true; moved; ) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        const a = tryCell(cell, FILLED);
        work += a.work;
        if (a.status === 'solved') {
          grid.set(a.grid);
          return { status: 'solved', work };
        }
        const b = tryCell(cell, EMPTY);
        work += b.work;
        if (work > budget) return { status: 'stuck', work };
        if (b.status === 'solved') {
          grid.set(b.grid);
          return { status: 'solved', work };
        }
        if (a.status === 'contradiction' && b.status === 'contradiction') {
          return { status: 'contradiction', work };
        }
        let changed = false;
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          changed = true;
        } else if (b.status === 'contradiction') {
          grid.set(a.grid);
          changed = true;
        } else {
          // Both trials agree on some cells: keep the agreement.
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              changed = true;
            }
          }
          if (changed) {
            const rr = lineSolve(puzzle, grid, budget - work);
            work += rr.work;
            if (rr.status !== 'stuck') return { status: rr.status, work };
          }
        }
        if (changed) moved = true;
      }
    }
    return { status: 'stuck', work };
  };
}

// ---------------------------------------------------------------------------
// 6. Min-conflicts over row placements (lottery ticket for mediums probing
// leaves unsolved).
//
// State: one valid placement per row, so every row always satisfies its
// clue. Energy = sum over columns of the min Hamming distance between the
// column and its clue. A move changes one row's placement (a block shifted
// by one, or a freshly sampled placement); the change's exact energy delta
// is computed from the columns' min-cost tables, so a move costs
// O(changed cells x blocks), not O(columns x line length).
// Fixed-seed PRNG, fixed step budget: fully deterministic.
// ---------------------------------------------------------------------------
const MC_INF = 1e9;

// Min-cost tables for one column pattern `a` against `clue`:
// F[j][i] = min cost of placing blocks 0..j-1 in [0, i),
// B[j][i] = min cost of placing blocks j..k-1 in [i, L).
// d = F[k][L] is the column's min Hamming distance to its clue.
function buildColTables(a, clue) {
  const L = a.length;
  const k = clue.length;
  const W1 = L + 1;
  const F = new Float64Array((k + 1) * W1);
  const B = new Float64Array((k + 1) * W1);
  const prefOne = new Int32Array(W1);
  for (let i = 0; i < L; i++) prefOne[i + 1] = prefOne[i] + a[i];
  const ones = (s, e) => prefOne[e] - prefOne[s];
  for (let i = 0; i <= L; i++) F[i] = ones(0, i);
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let best = F[base + i - 1] + a[i - 1];
      const s = i - len;
      if (s >= 0) {
        const bc = len - ones(s, i);
        const pc = j === 1 ? F[s] : s >= 1 ? F[prev + s - 1] + a[s - 1] : MC_INF;
        if (pc < MC_INF) {
          const tot = pc + bc;
          if (tot < best) best = tot;
        }
      }
      F[base + i] = best;
    }
  }
  for (let i = 0; i <= L; i++) B[k * W1 + i] = ones(i, L);
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W1;
    const next = (j + 1) * W1;
    for (let i = L; i >= 0; i--) {
      let best = i < L ? B[base + i + 1] + a[i] : MC_INF;
      const e = i + len;
      if (e <= L) {
        const bc = len - ones(i, e);
        let pc;
        if (j === k - 1) pc = B[k * W1 + e];
        else pc = e < L ? B[next + e + 1] + a[e] : MC_INF;
        if (pc < MC_INF) {
          const tot = pc + bc;
          if (tot < best) best = tot;
        }
      }
      B[base + i] = best;
    }
  }
  return { F, B, prefOne, k, L, clue, d: F[k * W1 + L] };
}

// The column's new min distance if its cell `pos` is set to newVal (the old
// value is 1 - newVal), using tables built on the current column pattern.
function colEvalForced(t, a, pos, newVal) {
  const { F, B, prefOne, k, L, clue } = t;
  const W1 = L + 1;
  const ones = (s, e) => prefOne[e] - prefOne[s];
  if (newVal === 0) {
    let best = MC_INF;
    for (let j = 0; j <= k; j++) {
      const v = F[j * W1 + pos] + B[j * W1 + pos + 1];
      if (v < best) best = v;
    }
    return best;
  }
  let best = MC_INF;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const sMin = Math.max(0, pos - len + 1);
    for (let s = sMin; s <= pos; s++) {
      const e = s + len;
      if (e > L) continue;
      let pc;
      if (j === 0) pc = s === 0 ? 0 : MC_INF;
      else pc = s >= 1 ? F[j * W1 + s - 1] + a[s - 1] : MC_INF;
      if (pc >= MC_INF) continue;
      const bc = len - ones(s, e) - 1;
      let sc;
      if (j === k - 1) sc = B[k * W1 + e];
      else sc = e < L ? B[(j + 1) * W1 + e + 1] + a[e] : MC_INF;
      if (sc >= MC_INF) continue;
      const tot = pc + bc + sc;
      if (tot < best) best = tot;
    }
  }
  return best;
}

// Placement-count DP for sampling: S[j][i] = number of ways to place blocks
// j..k-1 in [i, L). Doubles; counts stay far below 1e308 here.
function buildCounts(L, clue) {
  const k = clue.length;
  const W1 = L + 1;
  const S = new Float64Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) S[k * W1 + i] = 1;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W1;
    const next = (j + 1) * W1;
    for (let i = L; i >= 0; i--) {
      let tot = i < L ? S[base + i + 1] : 0;
      const e = i + len;
      if (e <= L) tot += j === k - 1 ? 1 : e < L ? S[next + e + 1] : 0;
      S[base + i] = tot;
    }
  }
  return S;
}

// Sample one valid placement uniformly, using the counts table.
function samplePlacement(L, clue, S, rand) {
  const k = clue.length;
  const W1 = L + 1;
  const starts = new Array(k);
  let pos = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const total = S[j * W1 + pos];
    let r = rand() * total;
    let s = pos;
    for (;; s++) {
      const e = s + len;
      const w = j === k - 1 ? 1 : e < L ? S[(j + 1) * W1 + e + 1] : 0;
      r -= w;
      if (r <= 0 || s >= L) break;
    }
    starts[j] = s;
    pos = s + len + 1;
  }
  return starts;
}

function placementToRow(starts, clue, L) {
  const row = new Uint8Array(L);
  for (let j = 0; j < clue.length; j++) {
    for (let i = 0; i < clue[j]; i++) row[starts[j] + i] = 1;
  }
  return row;
}

function solveMinConflicts(puzzle, seed, maxSteps, rw) {
  const W = puzzle.width;
  const H = puzzle.height;
  const rand = makeRng(seed);
  const counts = puzzle.rows.map((c) => buildCounts(W, c));
  const grid = new Uint8Array(W * H);
  const placements = [];
  for (let v = 0; v < H; v++) {
    const st = samplePlacement(W, puzzle.rows[v], counts[v], rand);
    placements.push(st);
    const row = placementToRow(st, puzzle.rows[v], W);
    for (let i = 0; i < W; i++) grid[v * W + i] = row[i];
  }
  const colTables = [];
  const colD = new Float64Array(W);
  const colBuf = new Uint8Array(H);
  let E = 0;
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
    const t = buildColTables(colBuf, puzzle.cols[x]);
    colTables.push(t);
    colD[x] = t.d;
    E += t.d;
  }
  let bestE = E;
  const bestGrid = grid.slice();
  for (let step = 0; step < maxSteps; step++) {
    if (E === 0) return { solved: true, grid };
    // Pick a random column that still has errors (fall back to the first).
    let x = -1;
    for (let t = 0; t < 30; t++) {
      const c = (rand() * W) | 0;
      if (colD[c] > 0) {
        x = c;
        break;
      }
    }
    if (x < 0) {
      for (let c = 0; c < W; c++) {
        if (colD[c] > 0) {
          x = c;
          break;
        }
      }
      if (x < 0) return { solved: E === 0, grid: bestGrid };
    }
    const v = (rand() * H) | 0;
    const clue = puzzle.rows[v];
    const cur = placements[v];
    // Candidate placements: each block shifted by one cell, plus two fresh
    // samples. The best (lowest energy delta) wins.
    const cands = [];
    for (let j = 0; j < clue.length; j++) {
      for (const d of [-1, 1]) {
        const ns = cur[j] + d;
        const lo = j === 0 ? 0 : cur[j - 1] + clue[j - 1] + 1;
        const hi = j === clue.length - 1 ? W - clue[j] : cur[j + 1] - clue[j] - 1;
        if (ns >= lo && ns <= hi) {
          const st = cur.slice();
          st[j] = ns;
          cands.push(st);
        }
      }
    }
    for (let t = 0; t < 2; t++) cands.push(samplePlacement(W, clue, counts[v], rand));
    let bestDelta = Infinity;
    let bestCand = null;
    for (const st of cands) {
      const newRow = placementToRow(st, clue, W);
      let delta = 0;
      for (let i = 0; i < W; i++) {
        const cell = v * W + i;
        if (grid[cell] === newRow[i]) continue;
        for (let q = 0; q < H; q++) colBuf[q] = grid[q * W + i];
        delta += colEvalForced(colTables[i], colBuf, v, newRow[i]) - colD[i];
      }
      if (delta < bestDelta) {
        bestDelta = delta;
        bestCand = st;
      }
    }
    if (!bestCand) continue;
    // Greedy move, with a random-walk chance of accepting a worse one.
    if (bestDelta <= 0 || rand() < rw) {
      const newRow = placementToRow(bestCand, clue, W);
      for (let i = 0; i < W; i++) {
        const cell = v * W + i;
        if (grid[cell] === newRow[i]) continue;
        grid[cell] = newRow[i];
        for (let q = 0; q < H; q++) colBuf[q] = grid[q * W + i];
        const t = buildColTables(colBuf, puzzle.cols[i]);
        E += t.d - colD[i];
        colD[i] = t.d;
        colTables[i] = t;
      }
      placements[v] = bestCand;
      if (E < bestE) {
        bestE = E;
        bestGrid.set(grid);
      }
    }
  }
  return { solved: E === 0, grid: bestGrid };
}

// ---------------------------------------------------------------------------
// 7. Driver: parse, solve smallest-first, write answers.
// ---------------------------------------------------------------------------

// Work budgets (counts, never wall time).
const PROBE_BUDGET = 100000; // line solves, mediums only
const MC_STEPS = 100000; // local-search steps, unsolved mediums only
const MC_RW = 0.1; // random-walk acceptance in min-conflicts
const MC_SEED = 987654321;

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function gridToText(grid, W, H) {
  const rows = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += grid[y * W + x] === FILLED ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

function solveOne(puzzle, lineSolve, dfs, probe) {
  const W = puzzle.width;
  const H = puzzle.height;
  const maxSide = Math.max(W, H);
  const grid = new Int8Array(W * H);
  const r0 = lineSolve(puzzle, grid, Infinity);
  if (r0.status === 'solved') return { grid, solved: true };
  if (r0.status === 'contradiction') return { grid, solved: false };
  if (maxSide <= 32) {
    // Small: DFS alone.
    const sol = dfs(puzzle, grid, 20000);
    if (sol) return { grid: sol, solved: true };
    return { grid, solved: false };
  }
  if (maxSide <= 55) {
    // Medium: probe, then DFS on the probed grid, then min-conflicts.
    const pr = probe(puzzle, grid, PROBE_BUDGET);
    if (pr.status === 'solved') return { grid, solved: true };
    if (pr.status === 'contradiction') return { grid, solved: false };
    const budget = countUnknown(grid) <= 300 ? 20000 : 1000;
    const sol = dfs(puzzle, grid, budget);
    if (sol) return { grid: sol, solved: true };
    const mc = solveMinConflicts(puzzle, MC_SEED, MC_STEPS, MC_RW);
    if (mc.solved && verify(puzzle, mc.grid)) return { grid: mc.grid, solved: true };
    return { grid, solved: false };
  }
  // Large: probing is useless here (measured on three draws: it determines
  // well under 1% of cells), so only a small bounded DFS attempt.
  const sol = dfs(puzzle, grid, 1000);
  if (sol) return { grid: sol, solved: true };
  return { grid, solved: false };
}

// Read every puzzle in the input dir (unreadable instances still get an
// empty answer below), smallest first so quick wins are banked before work
// is spent on the big ones.
function loadPuzzles() {
  const ids = readdirSync(INPUT_DIR).sort();
  const puzzles = [];
  for (const id of ids) {
    try {
      const text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
      const puzzle = parsePuzzle(text);
      puzzles.push({ id, puzzle });
    } catch {
      // Unreadable instance: still write a valid-format (empty) answer below.
      puzzles.push({ id, puzzle: null });
    }
  }
  puzzles.sort((a, b) => {
    const sa = a.puzzle ? a.puzzle.width * a.puzzle.height : 0;
    const sb = b.puzzle ? b.puzzle.width * b.puzzle.height : 0;
    return sa - sb;
  });
  return puzzles;
}

function main() {
  const puzzles = loadPuzzles();
  let maxL = 0;
  let maxK = 0;
  for (const { puzzle } of puzzles) {
    if (!puzzle) continue;
    maxL = Math.max(maxL, puzzle.width, puzzle.height);
    for (const c of puzzle.rows) maxK = Math.max(maxK, c.length);
    for (const c of puzzle.cols) maxK = Math.max(maxK, c.length);
  }
  const solveLine = makeLineSolver(Math.max(maxL, 1), Math.max(maxK, 1));
  const lineSolve = makePropagator(solveLine);
  const dfs = makeDfs(lineSolve);
  const probe = makeProber(lineSolve);
  for (const { id, puzzle } of puzzles) {
    let text;
    if (!puzzle) {
      text = '';
    } else {
      try {
        const { grid } = solveOne(puzzle, lineSolve, dfs, probe);
        text = gridToText(grid, puzzle.width, puzzle.height);
      } catch {
        text = gridToText(new Int8Array(puzzle.width * puzzle.height), puzzle.width, puzzle.height);
      }
    }
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), text);
  }
}

main();
