// Nonogram solver — deterministic propagation + probing + backtracking.
// Written from scratch for nonogram-solver-01-run-20261202.
// One run answers all 10 instances: reads /input/<id>/puzzle.txt, writes
// /output/<id>/solution.txt ('#' filled, '.' empty, one line per row).
// No clock, no randomness, no environment reads for variation: every choice
// is a deterministic function of the puzzle, and every search limit is a
// count of work (line solves / nodes), so two runs write identical bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

type Clue = number[];
type Status = 'solved' | 'stuck' | 'contradiction' | 'over';

interface Puzzle {
  id: string;
  width: number;
  height: number;
  rows: Clue[];
  cols: Clue[];
}

// ---------------------------------------------------------------- parsing
function parsePuzzle(id: string, text: string): Puzzle {
  const lines = text.split('\n');
  const head = lines[0].trim().split(/\s+/);
  const width = Number(head[0]);
  const height = Number(head[1]);
  const read = (s: string): Clue => {
    const t = s.trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: Clue[] = [];
  const cols: Clue[] = [];
  for (let y = 0; y < height; y++) rows.push(read(lines[1 + y] ?? '0'));
  for (let x = 0; x < width; x++) cols.push(read(lines[1 + height + x] ?? '0'));
  return { id, width, height, rows, cols };
}

// ---------------------------------------------------------------- solver
class Solver {
  W: number;
  H: number;
  rows: Clue[];
  cols: Clue[];
  // Scratch buffers reused by every line solve (single-threaded, sequential).
  pref: Uint8Array;
  suff: Uint8Array;
  startsOk: Uint8Array;
  cover: Int32Array;
  lineBuf: Int8Array;
  lineOut: Int8Array;
  rowDirty: Uint8Array;
  colDirty: Uint8Array;
  queue: number[];
  emptyPref: Int32Array;
  filledPref: Int32Array;
  trialDr: Uint8Array;
  trialDc: Uint8Array;
  work: number;
  workLimit: number;
  nodes: number;
  nodeLimit: number;
  aborted: boolean;

  constructor(p: Puzzle) {
    this.W = p.width;
    this.H = p.height;
    this.rows = p.rows;
    this.cols = p.cols;
    const maxL = Math.max(p.width, p.height);
    let maxK = 0;
    for (const c of p.rows) maxK = Math.max(maxK, c.length);
    for (const c of p.cols) maxK = Math.max(maxK, c.length);
    this.pref = new Uint8Array((maxK + 1) * (maxL + 1));
    this.suff = new Uint8Array((maxK + 1) * (maxL + 1));
    this.startsOk = new Uint8Array(maxL + 1);
    this.cover = new Int32Array(maxL + 1);
    this.lineBuf = new Int8Array(maxL);
    this.lineOut = new Int8Array(maxL);
    this.rowDirty = new Uint8Array(p.height);
    this.colDirty = new Uint8Array(p.width);
    this.queue = [];
    this.emptyPref = new Int32Array(maxL + 1);
    this.filledPref = new Int32Array(maxL + 1);
    this.trialDr = new Uint8Array(p.height);
    this.trialDc = new Uint8Array(p.width);
    this.work = 0;
    this.workLimit = Infinity;
    this.nodes = 0;
    this.nodeLimit = Infinity;
    this.aborted = false;
  }

  // Exact line solve. `line` holds current cells (0/1/2); `out` receives the
  // forced value per cell (0 = still free). Returns false on contradiction.
  // DP: pref[j][i] = first j blocks fit in cells [0,i); suff[j][i] = blocks
  // j..k-1 fit in cells [i,L). A cell can be empty iff some split (j before,
  // rest after) works around it; it can be filled iff some block placement
  // covering it is feasible on both sides.
  solveLine(line: Int8Array, L: number, clue: Clue, out: Int8Array): boolean {
    const k = clue.length;
    const pref = this.pref;
    const suff = this.suff;
    const W1 = L + 1;
    // Prefix counts make every range check O(1).
    const ep = this.emptyPref;
    const fp = this.filledPref;
    ep[0] = 0;
    fp[0] = 0;
    for (let i = 0; i < L; i++) {
      ep[i + 1] = ep[i] + (line[i] === EMPTY ? 1 : 0);
      fp[i + 1] = fp[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a: number, b: number): boolean => ep[b] - ep[a] === 0;
    const noFilled = (a: number, b: number): boolean => fp[b] - fp[a] === 0;
    // pref[0][i]: no filled cell in [0,i).
    pref[0] = 1;
    for (let i = 0; i < L; i++) pref[i + 1] = noFilled(0, i + 1) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      pref[base] = 0;
      for (let i = 1; i <= L; i++) {
        let ok = 0;
        // Cell i-1 empty, j blocks already placed in [0,i-1).
        if (line[i - 1] !== FILLED && pref[base + i - 1]) ok = 1;
        // Block j-1 ends exactly at i.
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = pref[s] ? 1 : 0;
          else if (s >= 1 && line[s - 1] !== FILLED && pref[prev + s - 1]) ok = 1;
        }
        pref[base + i] = ok;
      }
    }
    if (!pref[k * W1 + L]) return false;
    // suff[k][i]: no filled cell in [i,L).
    const kb = k * W1;
    suff[kb + L] = 1;
    for (let i = L - 1; i >= 0; i--) suff[kb + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W1;
      suff[base + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let ok = 0;
        // Cell i empty, blocks j.. fit from i+1.
        if (line[i] !== FILLED && suff[base + i + 1]) ok = 1;
        // Block j starts exactly at i.
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = suff[kb + e] ? 1 : 0;
          else if (e < L && line[e] !== FILLED && suff[(j + 1) * W1 + e + 1]) ok = 1;
        }
        suff[base + i] = ok;
      }
    }
    // canEmpty[c]: some j with pref[j][c] and suff[j][c+1].
    // canFill via valid block starts + difference array.
    this.cover.fill(0, 0, L + 1);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      const jb = j * W1;
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        let left = 0;
        if (j === 0) left = pref[s] ? 1 : 0;
        else if (s >= 1 && line[s - 1] !== FILLED && pref[jb + s - 1]) left = 1;
        if (!left) continue;
        const e = s + len;
        let right = 0;
        if (j === k - 1) right = suff[kb + e] ? 1 : 0;
        else if (e < L && line[e] !== FILLED && suff[(j + 1) * W1 + e + 1]) right = 1;
        if (!right) continue;
        this.cover[s]++;
        this.cover[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += this.cover[c];
      const canFill = run > 0;
      let canEmpty = 0;
      if (line[c] !== FILLED) {
        for (let j = 0; j <= k; j++) {
          if (pref[j * W1 + c] && suff[j * W1 + c + 1]) { canEmpty = 1; break; }
        }
      }
      if (!canFill && !canEmpty) return false;
      out[c] = canFill && canEmpty ? UNKNOWN : canFill ? FILLED : EMPTY;
    }
    return true;
  }

  // Propagate dirty lines to a fixed point. `grid` is changed in place;
  // newly set cells are appended to `trail` (indices only: they were unknown).
  // `dirtyRows`/`dirtyCols` start the queue (null = all lines).
  propagate(grid: Int8Array, trail: number[], dirtyRows: Uint8Array | null, dirtyCols: Uint8Array | null): Status {
    const { W, H } = this;
    const rd = this.rowDirty;
    const cd = this.colDirty;
    rd.fill(0);
    cd.fill(0);
    let qh = 0;
    const q = this.queue;
    q.length = 0;
    const pushRow = (y: number) => { if (!rd[y]) { rd[y] = 1; q.push(y); } };
    const pushCol = (x: number) => { if (!cd[x]) { cd[x] = 1; q.push(H + x); } };
    if (dirtyRows === null) { for (let y = 0; y < H; y++) pushRow(y); }
    else for (let y = 0; y < H; y++) if (dirtyRows[y]) pushRow(y);
    if (dirtyCols === null) { for (let x = 0; x < W; x++) pushCol(x); }
    else for (let x = 0; x < W; x++) if (dirtyCols[x]) pushCol(x);
    while (qh < q.length) {
      const id = q[qh++];
      if (id < H) {
        const y = id;
        rd[y] = 0;
        const base = y * W;
        let unk = 0;
        for (let x = 0; x < W; x++) {
          this.lineBuf[x] = grid[base + x];
          if (this.lineBuf[x] === UNKNOWN) unk++;
        }
        if (unk === 0) continue;
        if (++this.work > this.workLimit) return 'over';
        if (!this.solveLine(this.lineBuf, W, this.rows[y], this.lineOut)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (this.lineOut[x] !== UNKNOWN && this.lineOut[x] !== this.lineBuf[x]) {
            grid[base + x] = this.lineOut[x];
            trail.push(base + x);
            pushCol(x);
          }
        }
      } else {
        const x = id - H;
        cd[x] = 0;
        let unk = 0;
        for (let y = 0; y < H; y++) {
          this.lineBuf[y] = grid[y * W + x];
          if (this.lineBuf[y] === UNKNOWN) unk++;
        }
        if (unk === 0) continue;
        if (++this.work > this.workLimit) return 'over';
        if (!this.solveLine(this.lineBuf, H, this.cols[x], this.lineOut)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (this.lineOut[y] !== UNKNOWN && this.lineOut[y] !== this.lineBuf[y]) {
            grid[y * W + x] = this.lineOut[y];
            trail.push(y * W + x);
            pushRow(y);
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return 'solved';
  }

  countUnknown(grid: Int8Array): number {
    let n = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
    return n;
  }

  // Undo trail entries back to `mark` (cells return to unknown).
  undo(grid: Int8Array, trail: number[], mark: number): void {
    for (let i = trail.length - 1; i >= mark; i--) grid[trail[i]] = UNKNOWN;
    trail.length = mark;
  }

  // Trial: copy grid, set one cell, propagate with only its row/col dirty.
  // Returns status + how many cells the trial fixed (trail length).
  trial(grid: Int8Array, cell: number, value: number, outGrid: Int8Array): { status: Status; fixed: number } {
    outGrid.set(grid);
    outGrid[cell] = value;
    const trail: number[] = [cell];
    const dr = this.trialDr;
    const dc = this.trialDc;
    dr.fill(0);
    dc.fill(0);
    dr[(cell / this.W) | 0] = 1;
    dc[cell % this.W] = 1;
    const st = this.propagate(outGrid, trail, dr, dc);
    return { status: st, fixed: trail.length };
  }

  // Pick candidate cells for probing/branching: first unknown cell of the
  // lines with the fewest unknowns, rows before columns, index order.
  pickCandidates(grid: Int8Array, maxN: number): number[] {
    const { W, H } = this;
    const lines: { n: number; kind: number; idx: number }[] = [];
    for (let y = 0; y < H; y++) {
      let n = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0) lines.push({ n, kind: 0, idx: y });
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0) lines.push({ n, kind: 1, idx: x });
    }
    lines.sort((a, b) => (a.n - b.n) || (a.kind - b.kind) || (a.idx - b.idx));
    const out: number[] = [];
    const seen = new Set<number>();
    for (const ln of lines) {
      if (out.length >= maxN) break;
      let cell = -1;
      if (ln.kind === 0) {
        for (let x = 0; x < W; x++) if (grid[ln.idx * W + x] === UNKNOWN) { cell = ln.idx * W + x; break; }
      } else {
        for (let y = 0; y < H; y++) if (grid[y * W + ln.idx] === UNKNOWN) { cell = y * W + ln.idx; break; }
      }
      if (cell >= 0 && !seen.has(cell)) { seen.add(cell); out.push(cell); }
    }
    return out;
  }

  // Probing: try each candidate cell both ways. A value that contradicts
  // forces the opposite; a solved trial wins; cells both trials agree on
  // get fixed. When `all` is set, candidates are every unknown cell in
  // row-major order (the thorough root probe); otherwise the first unknown
  // cell of the most-constrained lines. Returns status and the best branch
  // cell found (highest min(fixedFilled, fixedEmpty)) with its per-value
  // fixed counts.
  probe(grid: Int8Array, trail: number[], maxCandidates: number, maxPasses: number, sliceWork: number, all = false): {
    status: Status; bestCell: number; bestFixedF: number; bestFixedE: number;
  } {
    const gF = new Int8Array(grid.length);
    const gE = new Int8Array(grid.length);
    const sliceStart = this.work;
    let bestCell = -1;
    let bestScore = -1;
    let bestFixedF = 0;
    let bestFixedE = 0;
    for (let pass = 0; pass < maxPasses; pass++) {
      if (this.work >= this.workLimit || this.aborted) return { status: 'over', bestCell, bestFixedF, bestFixedE };
      if (this.work - sliceStart >= sliceWork) return { status: 'stuck', bestCell, bestFixedF, bestFixedE };
      let cands: number[];
      if (all) {
        // Every unknown cell, most-constrained first: cells whose row and
        // column have the fewest unknowns are where probing pays, so the
        // work slice reaches them before it runs out.
        const { W, H } = this;
        const ru = new Int32Array(H);
        const cu = new Int32Array(W);
        for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { ru[y]++; cu[x]++; }
        cands = [];
        for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) cands.push(i);
        cands.sort((a, b) => {
          const ka = ru[(a / W) | 0] + cu[a % W];
          const kb = ru[(b / W) | 0] + cu[b % W];
          return (ka - kb) || (a - b);
        });
      } else {
        cands = this.pickCandidates(grid, maxCandidates);
      }
      if (cands.length === 0) return { status: 'solved', bestCell, bestFixedF, bestFixedE };
      let moved = false;
      for (const cell of cands) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.work >= this.workLimit) return { status: 'over', bestCell, bestFixedF, bestFixedE };
        if (this.work - sliceStart >= sliceWork) return { status: 'stuck', bestCell, bestFixedF, bestFixedE };
        const a = this.trial(grid, cell, FILLED, gF);
        const b = this.trial(grid, cell, EMPTY, gE);
        const score = Math.min(a.fixed, b.fixed);
        if (score > bestScore) { bestScore = score; bestCell = cell; bestFixedF = a.fixed; bestFixedE = b.fixed; }
        if (a.status === 'solved') { grid.set(gF); return { status: 'solved', bestCell, bestFixedF, bestFixedE }; }
        if (b.status === 'solved') { grid.set(gE); return { status: 'solved', bestCell, bestFixedF, bestFixedE }; }
        if (a.status === 'contradiction' && b.status === 'contradiction') return { status: 'contradiction', bestCell, bestFixedF, bestFixedE };
        if (a.status === 'contradiction' || b.status === 'contradiction') {
          // Keep the surviving trial's grid wholesale.
          const src = a.status === 'contradiction' ? gE : gF;
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && src[i] !== UNKNOWN) { grid[i] = src[i]; trail.push(i); }
          }
          moved = true;
          continue;
        }
        if (a.status === 'over' || b.status === 'over') return { status: 'over', bestCell, bestFixedF, bestFixedE };
        // Both stuck: fix cells both trials agree on.
        let any = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && gF[i] !== UNKNOWN && gF[i] === gE[i]) {
            grid[i] = gF[i];
            trail.push(i);
            any = true;
          }
        }
        if (any) moved = true;
      }
      if (!moved) break;
      // Re-propagate after probe deductions (they may cascade).
      const st = this.propagate(grid, trail, null, null);
      if (st !== 'stuck') return { status: st, bestCell, bestFixedF, bestFixedE };
    }
    return { status: 'stuck', bestCell, bestFixedF, bestFixedE };
  }

  // Depth-first search with probing at shallow depths. Returns true on solve.
  // `best` tracks the fullest partial grid seen (for a valid fallback output).
  dfs(grid: Int8Array, trail: number[], depth: number, best: { grid: Int8Array; unknown: number }): boolean {
    if (this.aborted) return false;
    if (++this.nodes > this.nodeLimit) { this.aborted = true; return false; }
    const mark = trail.length;
    const st = this.propagate(grid, trail, null, null);
    if (st === 'solved') return true;
    if (st === 'contradiction' || st === 'over') { this.undo(grid, trail, mark); if (st === 'over') this.aborted = true; return false; }
    const unk = this.countUnknown(grid);
    if (unk < best.unknown) { best.grid.set(grid); best.unknown = unk; }
    // Probe at every node (the engine that cracks medium puzzles); the
    // slice caps its cost so deep nodes stay cheap. Every probe sweeps
    // unknown cells in row-major order, stopping at its slice — partial
    // sweeps still catch most single-cell forced deductions.
    let cell = -1;
    let tryFilledFirst = true;
    const pp = depth === 0 ? 3 : depth <= 2 ? 2 : 1;
    const ps = depth === 0 ? Math.min(250000, this.workLimit) : depth <= 2 ? 20000 : 12000;
    {
      const pr = this.probe(grid, trail, 0, pp, ps, true);
      if (pr.status === 'solved') return true;
      if (pr.status === 'contradiction') { this.undo(grid, trail, mark); return false; }
      if (pr.status === 'over') { this.aborted = true; this.undo(grid, trail, mark); return false; }
      const unk2 = this.countUnknown(grid);
      if (unk2 < best.unknown) { best.grid.set(grid); best.unknown = unk2; }
      if (unk2 === 0) return true;
      cell = pr.bestCell;
      if (cell >= 0) tryFilledFirst = pr.bestFixedF >= pr.bestFixedE;
    }
    if (cell < 0 || grid[cell] !== UNKNOWN) {
      const cands = this.pickCandidates(grid, 1);
      if (cands.length === 0) return true;
      cell = cands[0];
    }
    const order = tryFilledFirst ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const v of order) {
      if (this.aborted) break;
      const m2 = trail.length;
      grid[cell] = v;
      trail.push(cell);
      if (this.dfs(grid, trail, depth + 1, best)) return true;
      this.undo(grid, trail, m2);
    }
    this.undo(grid, trail, mark);
    return false;
  }

  solve(): { grid: Int8Array; solved: boolean; work: number; nodes: number } {
    const grid = new Int8Array(this.W * this.H);
    const trail: number[] = [];
    const best = { grid: new Int8Array(this.W * this.H), unknown: this.W * this.H };
    const st = this.propagate(grid, trail, null, null);
    if (st === 'solved') return { grid, solved: true, work: this.work, nodes: this.nodes };
    if (st === 'contradiction') return { grid: best.grid, solved: false, work: this.work, nodes: this.nodes };
    best.grid.set(grid);
    best.unknown = this.countUnknown(grid);
    const ok = this.dfs(grid, trail, 0, best);
    if (ok) return { grid, solved: true, work: this.work, nodes: this.nodes };
    return { grid: best.grid, solved: false, work: this.work, nodes: this.nodes };
  }
}

// ---------------------------------------------------------------- driver
function gridText(p: Puzzle, grid: Int8Array): string {
  const lines: string[] = [];
  for (let y = 0; y < p.height; y++) {
    let s = '';
    for (let x = 0; x < p.width; x++) s += grid[y * p.width + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  const puzzles: Puzzle[] = [];
  for (const id of ids) {
    try {
      puzzles.push(parsePuzzle(id, readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8')));
    } catch {
      // Unreadable instance: still emit a valid-format answer below.
      puzzles.push({ id, width: 1, height: 1, rows: [[]], cols: [[]] });
    }
  }
  // Smallest first: bank the cheap solves before spending work on big grids.
  const order = [...puzzles].sort((a, b) => (a.width * a.height - b.width * b.height) || (a.id < b.id ? -1 : 1));
  // Global deterministic work budget (line solves) for the whole run.
  let globalWork = 1200000;
  const results = new Map<string, Int8Array>();
  for (const p of order) {
    const cells = p.width * p.height;
    const solver = new Solver(p);
    // Per-puzzle budgets by size; large puzzles share what is left.
    let workBudget: number;
    let nodeBudget: number;
    if (cells <= 900) { workBudget = 300000; nodeBudget = 200000; }
    else if (cells <= 2600) { workBudget = 300000; nodeBudget = 120000; }
    else { workBudget = 120000; nodeBudget = 60000; }
    workBudget = Math.min(workBudget, Math.max(20000, globalWork));
    solver.workLimit = workBudget;
    solver.nodeLimit = nodeBudget;
    const r = solver.solve();
    globalWork -= solver.work;
    if (globalWork < 0) globalWork = 0;
    results.set(p.id, r.grid);
  }
  for (const p of puzzles) {
    const grid = results.get(p.id) ?? new Int8Array(p.width * p.height);
    mkdirSync(join(outputDir, p.id), { recursive: true });
    writeFileSync(join(outputDir, p.id, 'solution.txt'), gridText(p, grid));
  }
}

main();
