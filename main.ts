// Nonogram Solver - Single file, deterministic, Node 22 compatible

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

type Cell = 0 | 1 | 2;
type Grid = Cell[][];
type Clues = number[][];

interface Puzzle {
  id: string;
  width: number;
  height: number;
  rowClues: Clues;
  colClues: Clues;
}

interface Placement {
  cells: Cell[];
}

let workCounter = 0;
let workBudget = 0;
let budgetExhausted = false;

// Fix 1: Track placement counts and completion status per line from propagation
let rowPlacementCounts: number[] = [];
let rowCompleted: boolean[] = [];
let colPlacementCounts: number[] = [];
let colCompleted: boolean[] = [];

// Exact placement counts for branching tie-breaking (high cap)
let rowExactPlacementCounts: number[] = [];
let colExactPlacementCounts: number[] = [];

// Fix 3: Per-puzzle lineSolve cache
let lineSolveCache: Map<string, { cells: Cell[]; contradiction: boolean; budgetExhausted: boolean; placementCount: number; completed: boolean }> | null = null;

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n').map(l => l.trim());
  const [width, height] = lines[0].split(' ').map(Number);
  const rowClues: Clues = [];
  const colClues: Clues = [];

  for (let i = 1; i <= height; i++) {
    const line = lines[i];
    rowClues.push(line === '0' ? [] : line.split(' ').map(Number));
  }
  for (let i = height + 1; i <= height + width; i++) {
    const line = lines[i];
    colClues.push(line === '0' ? [] : line.split(' ').map(Number));
  }

  return { id: '', width, height, rowClues, colClues };
}

function createGrid(height: number, width: number): Grid {
  return Array.from({ length: height }, () => Array(width).fill(UNKNOWN));
}

function getRow(grid: Grid, r: number): Cell[] {
  return grid[r];
}

function getCol(grid: Grid, c: number): Cell[] {
  return grid.map(row => row[c]);
}

function setRow(grid: Grid, r: number, cells: Cell[]): void {
  grid[r] = cells.slice();
}

function setCol(grid: Grid, c: number, cells: Cell[]): void {
  for (let r = 0; r < grid.length; r++) {
    grid[r][c] = cells[r];
  }
}

function* generatePlacements(clues: number[], length: number, fixed: Cell[]): Generator<Cell[]> {
  const blocks = clues.length;
  const current = Array(length).fill(UNKNOWN);

  function* rec(blockIdx: number, pos: number): Generator<Cell[], boolean, void> {
    workCounter++;
    if (workCounter > workBudget) {
      budgetExhausted = true;
      return false;
    }

    if (blockIdx === blocks) {
      // All blocks placed - fill tail with EMPTY
      for (let i = pos; i < length; i++) {
        if (fixed[i] === FILLED) return true; // contradiction: fixed FILLED in tail
        current[i] = EMPTY;
      }
      yield current.slice();
      // Backtrack: restore tail to UNKNOWN
      for (let i = pos; i < length; i++) {
        current[i] = UNKNOWN;
      }
      return true;
    }

    const blockLen = clues[blockIdx];
    // Min space needed for remaining blocks + their mandatory separators (no trailing separator)
    const remaining = clues.slice(blockIdx + 1);
    const minRemaining = remaining.length === 0 ? 0 : remaining.reduce((a, b) => a + b, 0) + remaining.length - 1;
    const maxStart = length - blockLen - minRemaining;

    for (let start = pos; start <= maxStart; start++) {
      // Check gap [pos, start) - must be EMPTY, check compatibility
      let ok = true;
      for (let i = pos; i < start; i++) {
        if (fixed[i] === FILLED) { ok = false; break; }
        current[i] = EMPTY;
      }
      if (!ok) {
        for (let i = pos; i < start; i++) current[i] = UNKNOWN;
        continue;
      }

      // Check block [start, start + blockLen) - must be FILLED, check compatibility
      for (let i = start; i < start + blockLen; i++) {
        if (fixed[i] === EMPTY) { ok = false; break; }
        current[i] = FILLED;
      }
      if (!ok) {
        for (let i = pos; i < start + blockLen; i++) current[i] = UNKNOWN;
        continue;
      }

      const afterBlock = start + blockLen;

      if (blockIdx < blocks - 1) {
        // Not last block: need separator EMPTY at afterBlock
        if (fixed[afterBlock] === FILLED) {
          for (let i = pos; i < afterBlock; i++) current[i] = UNKNOWN;
          continue;
        }
        current[afterBlock] = EMPTY;
        // Recurse for next block, starting after the separator
        yield* rec(blockIdx + 1, afterBlock + 1);
        if (budgetExhausted) return false;
        // Backtrack: clear from pos onward for next iteration
        for (let i = pos; i < length; i++) current[i] = UNKNOWN;
      } else {
        // Last block: no mandatory separator, tail starts at afterBlock
        // Recurse to leaf which will fill tail [afterBlock, length) with EMPTY
        yield* rec(blocks, afterBlock);
        if (budgetExhausted) return false;
        // Backtrack: clear from pos onward for next iteration
        for (let i = pos; i < length; i++) current[i] = UNKNOWN;
      }

      if (workCounter > workBudget) {
        budgetExhausted = true;
        return false;
      }
    }
    return true;
  }

  yield* rec(0, 0);
}

function lineCacheKey(isRow: boolean, index: number, fixed: Cell[]): string {
  return (isRow ? 'r' : 'c') + index + ':' + fixed.map(c => c.toString()).join('');
}

function lineSolve(clues: number[], fixed: Cell[], cacheKey?: string, isRow?: boolean, index?: number): { cells: Cell[]; contradiction: boolean; budgetExhausted: boolean; placementCount: number; completed: boolean } {
  // Fix 3: Check cache first
  if (cacheKey && lineSolveCache) {
    const cached = lineSolveCache.get(cacheKey);
    if (cached) return cached;
  }

  const n = fixed.length;
  const m = clues.length;
  const CAP = 1001;
  const EXACT_CAP = 1000000000000; // 1e12, enough for 3.5 trillion

  // canE(i) := fixed[i] !== FILLED
  // canF(i) := fixed[i] !== EMPTY
  const canE = fixed.map(c => c !== FILLED);
  const canF = fixed.map(c => c !== EMPTY);

  // Prefix counts of cells that cannot fill (for O(1) fillRange)
  const cannotFillPrefix = new Array(n + 1).fill(0);
  for (let i = 0; i < n; i++) {
    cannotFillPrefix[i + 1] = cannotFillPrefix[i] + (canF[i] ? 0 : 1);
  }
  function fillRange(s: number, e: number): boolean {
    // [s, e) - no cannot-fill cell
    return cannotFillPrefix[e] - cannotFillPrefix[s] === 0;
  }

  // Forward tables: f[k][i] and g[k][i]
  // f[k][i]: prefix [0,i) tiled by blocks [0,k), AND (i==0 OR cell i-1 is EMPTY) [gap state]
  // g[k][i]: prefix [0,i) tiled by blocks [0,k), AND block k-1 ends exactly at i (cell i-1 is FILLED) [block-end state]
  const f = Array.from({ length: m + 1 }, () => Array(n + 1).fill(false));
  const g = Array.from({ length: m + 1 }, () => Array(n + 1).fill(false));

  // Counting tables (capped at CAP=1001 for return value)
  const fc = Array.from({ length: m + 1 }, () => Array(n + 1).fill(0));
  const gc = Array.from({ length: m + 1 }, () => Array(n + 1).fill(0));
  // Exact counting tables (high cap for branching tie-breaking)
  const fc_exact = Array.from({ length: m + 1 }, () => Array(n + 1).fill(0));
  const gc_exact = Array.from({ length: m + 1 }, () => Array(n + 1).fill(0));

  // Base case
  f[0][0] = true;
  fc[0][0] = 1;
  fc_exact[0][0] = 1;

  // Compute forward tables
  for (let i = 1; i <= n; i++) {
    for (let k = 0; k <= m; k++) {
      // f[k][i] := (f[k][i-1] || g[k][i-1]) && canE(i-1)
      const fromF = f[k][i - 1];
      const fromG = g[k][i - 1];
      if ((fromF || fromG) && canE[i - 1]) {
        f[k][i] = true;
        let sum = 0;
        let sum_exact = 0;
        if (fromF) { sum += fc[k][i - 1]; sum_exact += fc_exact[k][i - 1]; }
        if (fromG) { sum += gc[k][i - 1]; sum_exact += gc_exact[k][i - 1]; }
        fc[k][i] = Math.min(CAP, sum);
        fc_exact[k][i] = Math.min(EXACT_CAP, sum_exact);
      }

      // g[k][i] (k>=1, L=b[k-1], i>=L) := f[k-1][i-L] && fillRange(i-L, i)
      if (k >= 1) {
        const L = clues[k - 1];
        if (i >= L) {
          if (f[k - 1][i - L] && fillRange(i - L, i)) {
            g[k][i] = true;
            gc[k][i] = Math.min(CAP, fc[k - 1][i - L]);
            gc_exact[k][i] = Math.min(EXACT_CAP, fc_exact[k - 1][i - L]);
          }
        }
      }
    }
  }

  // Backward tables: run on reversed line
  const revFixed = fixed.slice().reverse();
  const revClues = clues.slice().reverse();

  const revCanE = revFixed.map(c => c !== FILLED);
  const revCanF = revFixed.map(c => c !== EMPTY);

  const revCannotFillPrefix = new Array(n + 1).fill(0);
  for (let i = 0; i < n; i++) {
    revCannotFillPrefix[i + 1] = revCannotFillPrefix[i] + (revCanF[i] ? 0 : 1);
  }
  function revFillRange(s: number, e: number): boolean {
    return revCannotFillPrefix[e] - revCannotFillPrefix[s] === 0;
  }

  const Rf = Array.from({ length: m + 1 }, () => Array(n + 1).fill(false));
  const Rg = Array.from({ length: m + 1 }, () => Array(n + 1).fill(false));

  Rf[0][0] = true;

  for (let i = 1; i <= n; i++) {
    for (let k = 0; k <= m; k++) {
      const fromF = Rf[k][i - 1];
      const fromG = Rg[k][i - 1];
      if ((fromF || fromG) && revCanE[i - 1]) {
        Rf[k][i] = true;
      }
      if (k >= 1) {
        const L = revClues[k - 1];
        if (i >= L) {
          if (Rf[k - 1][i - L] && revFillRange(i - L, i)) {
            Rg[k][i] = true;
          }
        }
      }
    }
  }

  // Helper functions for cell feasibility
  function anyF(k: number, i: number): boolean {
    return f[k][i] || g[k][i];
  }

  function anyB(k: number, j: number): boolean {
    // suffix [j, n) can be tiled by blocks [k, m)
    // maps to reversed: prefix of length n-j tiled by first m-k blocks
    return Rf[m - k][n - j] || Rg[m - k][n - j];
  }

  // Check contradiction
  const hasTiling = f[m][n] || g[m][n];
  if (!hasTiling) {
    const result = { cells: [], contradiction: true, budgetExhausted: false, placementCount: 0, completed: true };
    if (cacheKey && lineSolveCache) lineSolveCache.set(cacheKey, result);
    return result;
  }

  // Placement count from counting tables (capped for return value)
  const totalCount = Math.min(CAP, fc[m][n] + gc[m][n]);
  // Exact placement count for branching tie-breaking
  const exactCount = Math.min(EXACT_CAP, fc_exact[m][n] + gc_exact[m][n]);
  if (isRow !== undefined && index !== undefined) {
    if (isRow) rowExactPlacementCounts[index] = exactCount;
    else colExactPlacementCounts[index] = exactCount;
  }

  // Cell deductions
  const resultCells: Cell[] = fixed.slice();
  for (let i = 0; i < n; i++) {
    if (resultCells[i] !== UNKNOWN) continue;

    // cellCanEmpty(i) := canE(i) && exists k in 0..m: anyF(k, i) && anyB(k, i+1)
    let cellCanEmpty = false;
    if (canE[i]) {
      for (let k = 0; k <= m; k++) {
        if (anyF(k, i) && anyB(k, i + 1)) {
          cellCanEmpty = true;
          break;
        }
      }
    }

    // cellCanFill(i) := exists block k and start s with s <= i < s+b[k]:
    // f[k][s] && fillRange(s, s+b[k]) && ( s+b[k] == n ? (k+1 == m) : ( canE(s+b[k]) && anyB(k+1, s+b[k]+1) ) )
    let cellCanFill = false;
    for (let k = 0; k < m; k++) {
      const L = clues[k];
      // s can range from max(0, i-L+1) to min(i, n-L)
      const sMin = Math.max(0, i - L + 1);
      const sMax = Math.min(i, n - L);
      for (let s = sMin; s <= sMax; s++) {
        if (!f[k][s]) continue;
        if (!fillRange(s, s + L)) continue;
        const after = s + L;
        if (after === n) {
          if (k + 1 === m) {
            cellCanFill = true;
            break;
          }
        } else {
          if (canE[after] && anyB(k + 1, after + 1)) {
            cellCanFill = true;
            break;
          }
        }
      }
      if (cellCanFill) break;
    }

    if (cellCanFill && !cellCanEmpty) {
      resultCells[i] = FILLED;
    } else if (cellCanEmpty && !cellCanFill) {
      resultCells[i] = EMPTY;
    }
    // else leave UNKNOWN
  }

  // Increment workCounter by n * (m+1) per lineSolve call (deterministic work proxy)
  workCounter += n * (m + 1);
  if (workCounter > workBudget) {
    budgetExhausted = true;
    const result = { cells: resultCells, contradiction: false, budgetExhausted: true, placementCount: totalCount, completed: false };
    if (cacheKey && lineSolveCache) lineSolveCache.set(cacheKey, result);
    return result;
  }

  const result = { cells: resultCells, contradiction: false, budgetExhausted: false, placementCount: totalCount, completed: true };
  if (cacheKey && lineSolveCache) lineSolveCache.set(cacheKey, result);
  return result;
}

function solveLines(grid: Grid, rowClues: Clues, colClues: Clues): { changed: boolean; contradiction: boolean; budgetExhausted: boolean } {
  let changed = false;
  const height = grid.length;
  const width = grid[0].length;

  // Solve rows
  for (let r = 0; r < height; r++) {
    const fixed = getRow(grid, r);
    const cacheKey = lineCacheKey(true, r, fixed);
    const result = lineSolve(rowClues[r], fixed, cacheKey, true, r);
    rowPlacementCounts[r] = result.placementCount;
    rowCompleted[r] = result.completed;
    if (result.budgetExhausted) return { changed, contradiction: false, budgetExhausted: true };
    if (result.contradiction) return { changed, contradiction: true, budgetExhausted: false };
    for (let c = 0; c < width; c++) {
      if (result.cells[c] !== UNKNOWN && grid[r][c] === UNKNOWN) {
        grid[r][c] = result.cells[c];
        changed = true;
      } else if (result.cells[c] !== UNKNOWN && grid[r][c] !== result.cells[c]) {
        return { changed, contradiction: true, budgetExhausted: false };
      }
    }
  }

  // Solve columns
  for (let c = 0; c < width; c++) {
    const fixed = getCol(grid, c);
    const cacheKey = lineCacheKey(false, c, fixed);
    const result = lineSolve(colClues[c], fixed, cacheKey, false, c);
    colPlacementCounts[c] = result.placementCount;
    colCompleted[c] = result.completed;
    if (result.budgetExhausted) return { changed, contradiction: false, budgetExhausted: true };
    if (result.contradiction) return { changed, contradiction: true, budgetExhausted: false };
    for (let r = 0; r < height; r++) {
      if (result.cells[r] !== UNKNOWN && grid[r][c] === UNKNOWN) {
        grid[r][c] = result.cells[r];
        changed = true;
      } else if (result.cells[r] !== UNKNOWN && grid[r][c] !== result.cells[r]) {
        return { changed, contradiction: true, budgetExhausted: false };
      }
    }
  }

  return { changed, contradiction: false, budgetExhausted: false };
}

function solveToFixpoint(grid: Grid, rowClues: Clues, colClues: Clues): { contradiction: boolean; budgetExhausted: boolean } {
  const height = grid.length;
  const width = grid[0].length;
  const totalLines = height + width;

  // Queue as array with head index (FIFO)
  const queue: number[] = [];
  const inQueue = new Array(totalLines).fill(false);

  // Initialize: all rows (0..height-1) then all columns (height..height+width-1)
  for (let r = 0; r < height; r++) {
    queue.push(r);
    inQueue[r] = true;
  }
  for (let c = 0; c < width; c++) {
    queue.push(height + c);
    inQueue[height + c] = true;
  }

  let head = 0;
  while (head < queue.length) {
    const lineIdx = queue[head++];
    const isRow = lineIdx < height;
    const idx = isRow ? lineIdx : lineIdx - height;

    // Solve this line
    const fixed = isRow ? getRow(grid, idx) : getCol(grid, idx);
    const cacheKey = lineCacheKey(isRow, idx, fixed);
    const result = lineSolve(isRow ? rowClues[idx] : colClues[idx], fixed, cacheKey, isRow, idx);

    if (isRow) {
      rowPlacementCounts[idx] = result.placementCount;
      rowCompleted[idx] = result.completed;
    } else {
      colPlacementCounts[idx] = result.placementCount;
      colCompleted[idx] = result.completed;
    }

    if (result.budgetExhausted) return { contradiction: false, budgetExhausted: true };
    if (result.contradiction) return { contradiction: true, budgetExhausted: false };

    // Apply changes and track which cells changed
    const changedCells: { r: number; c: number }[] = [];
    if (isRow) {
      for (let c = 0; c < width; c++) {
        if (result.cells[c] !== UNKNOWN && grid[idx][c] === UNKNOWN) {
          grid[idx][c] = result.cells[c];
          changedCells.push({ r: idx, c });
        } else if (result.cells[c] !== UNKNOWN && grid[idx][c] !== result.cells[c]) {
          return { contradiction: true, budgetExhausted: false };
        }
      }
    } else {
      for (let r = 0; r < height; r++) {
        if (result.cells[r] !== UNKNOWN && grid[r][idx] === UNKNOWN) {
          grid[r][idx] = result.cells[r];
          changedCells.push({ r, c: idx });
        } else if (result.cells[r] !== UNKNOWN && grid[r][idx] !== result.cells[r]) {
          return { contradiction: true, budgetExhausted: false };
        }
      }
    }

    // Enqueue crossing lines for each changed cell
    for (const { r, c } of changedCells) {
      // Enqueue crossing column for changed row cell
      const colQueueIdx = height + c;
      if (!inQueue[colQueueIdx]) {
        queue.push(colQueueIdx);
        inQueue[colQueueIdx] = true;
      }
      // Enqueue crossing row for changed column cell
      const rowQueueIdx = r;
      if (!inQueue[rowQueueIdx]) {
        queue.push(rowQueueIdx);
        inQueue[rowQueueIdx] = true;
      }
    }

    // Mark this line as no longer in queue (allows re-enqueueing if needed later)
    inQueue[lineIdx] = false;
  }

  return { contradiction: false, budgetExhausted: false };
}

function isComplete(grid: Grid): boolean {
  for (const row of grid) {
    for (const cell of row) {
      if (cell === UNKNOWN) return false;
    }
  }
  return true;
}

function countPlacements(clues: Clues, grid: Grid, isRow: boolean): number[] {
  const counts: number[] = [];
  const lines = isRow ? grid.length : grid[0].length;
  const len = isRow ? grid[0].length : grid.length;
  const CAP = 129;

  for (let i = 0; i < lines; i++) {
    if (budgetExhausted) { counts.push(CAP); continue; }
    const fixed = isRow ? getRow(grid, i) : getCol(grid, i);
    let count = 0;
    for (const _placement of generatePlacements(clues[i], len, fixed)) {
      count++;
      if (count >= CAP) break;
    }
    counts.push(count);
    if (budgetExhausted) { counts.push(CAP); }
  }
  return counts;
}

function findBestBranch(grid: Grid, rowClues: Clues, colClues: Clues): { isRow: boolean; index: number; placements: Placement[] } | null {
  const height = grid.length;
  const width = grid[0].length;
  const COLLECT_CAP = 2048;

  let bestIsRow = false;
  let bestIndex = -1;
  let minCount = Infinity;

  // Scan rows top-down
  for (let r = 0; r < height; r++) {
    const fixed = getRow(grid, r);
    if (!fixed.includes(UNKNOWN)) continue;
    const count = rowPlacementCounts[r];
    if (count > 1 && count < minCount) {
      minCount = count;
      bestIsRow = true;
      bestIndex = r;
    }
  }

  // Scan columns left-to-right
  for (let c = 0; c < width; c++) {
    const fixed = getCol(grid, c);
    if (!fixed.includes(UNKNOWN)) continue;
    const count = colPlacementCounts[c];
    if (count > 1 && count < minCount) {
      minCount = count;
      bestIsRow = false;
      bestIndex = c;
    }
  }

  if (bestIndex === -1 || budgetExhausted) return null;

  // Collect placements for the best line (up to COLLECT_CAP)
  const collected: Placement[] = [];
  if (bestIsRow) {
    const fixed = getRow(grid, bestIndex);
    for (const placement of generatePlacements(rowClues[bestIndex], width, fixed)) {
      collected.push({ cells: placement });
      if (collected.length >= COLLECT_CAP) break;
    }
  } else {
    const fixed = getCol(grid, bestIndex);
    for (const placement of generatePlacements(colClues[bestIndex], height, fixed)) {
      collected.push({ cells: placement });
      if (collected.length >= COLLECT_CAP) break;
    }
  }

  return { isRow: bestIsRow, index: bestIndex, placements: collected };
}

function verifySolution(grid: Grid, rowClues: Clues, colClues: Clues): boolean {
  const height = grid.length;
  const width = grid[0].length;

  // Verify rows
  for (let r = 0; r < height; r++) {
    const runs: number[] = [];
    let count = 0;
    for (let c = 0; c < width; c++) {
      if (grid[r][c] === FILLED) {
        count++;
      } else if (count > 0) {
        runs.push(count);
        count = 0;
      }
    }
    if (count > 0) runs.push(count);
    const expected = rowClues[r];
    if (runs.length !== expected.length) return false;
    for (let i = 0; i < runs.length; i++) {
      if (runs[i] !== expected[i]) return false;
    }
  }

  // Verify columns
  for (let c = 0; c < width; c++) {
    const runs: number[] = [];
    let count = 0;
    for (let r = 0; r < height; r++) {
      if (grid[r][c] === FILLED) {
        count++;
      } else if (count > 0) {
        runs.push(count);
        count = 0;
      }
    }
    if (count > 0) runs.push(count);
    const expected = colClues[c];
    if (runs.length !== expected.length) return false;
    for (let i = 0; i < runs.length; i++) {
      if (runs[i] !== expected[i]) return false;
    }
  }

  return true;
}

function search(grid: Grid, rowClues: Clues, colClues: Clues): Grid | null {
  workCounter++; // Count search node
  if (workCounter > workBudget) {
    budgetExhausted = true;
    return null;
  }

  const fixpoint = solveToFixpoint(grid, rowClues, colClues);
  if (fixpoint.budgetExhausted) return null;
  if (fixpoint.contradiction) return null;

  if (isComplete(grid)) {
    if (verifySolution(grid, rowClues, colClues)) {
      return grid.map(row => row.slice());
    }
    return null;
  }

  const branch = findBestBranch(grid, rowClues, colClues);
  if (!branch || budgetExhausted) return null;

  const { isRow, index, placements } = branch;
  const height = grid.length;
  const width = grid[0].length;

  for (const placement of placements) {
    // Save entire grid state
    const savedGrid = grid.map(row => row.slice());

    // Apply placement
    if (isRow) {
      setRow(grid, index, placement.cells);
    } else {
      setCol(grid, index, placement.cells);
    }

    const result = search(grid, rowClues, colClues);
    if (result) return result;

    // Restore entire grid
    for (let r = 0; r < height; r++) {
      grid[r] = savedGrid[r].slice();
    }

    if (budgetExhausted) return null;
  }

  return null;
}

function gridToString(grid: Grid): string {
  const lines: string[] = [];
  for (const row of grid) {
    let line = '';
    for (const cell of row) {
      line += cell === FILLED ? '#' : '.';
    }
    lines.push(line);
  }
  return lines.join('\n') + '\n';
}

async function main(): Promise<void> {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';

  // Read puzzle directories
  const fs = await import('node:fs/promises');
  const path = await import('node:path');

  const entries = await fs.readdir(inputDir, { withFileTypes: true });
  const puzzleDirs = entries
    .filter(e => e.isDirectory())
    .map(e => e.name)
    .sort();

  for (const id of puzzleDirs) {
    const puzzlePath = path.join(inputDir, id, 'puzzle.txt');
    const text = await fs.readFile(puzzlePath, 'utf-8');
    const puzzle = parsePuzzle(text);
    puzzle.id = id;

    const area = puzzle.width * puzzle.height;
    const baseWorkBudget = Math.min(3000 * area + 200000, 12000000);
    workCounter = 0;
    workBudget = baseWorkBudget;
    budgetExhausted = false;

    // Initialize tracking arrays per puzzle
    rowPlacementCounts = new Array(puzzle.height).fill(0);
    rowCompleted = new Array(puzzle.height).fill(false);
    colPlacementCounts = new Array(puzzle.width).fill(0);
    colCompleted = new Array(puzzle.width).fill(false);
    // Exact placement counts for branching (high cap)
    rowExactPlacementCounts = new Array(puzzle.height).fill(0);
    colExactPlacementCounts = new Array(puzzle.width).fill(0);

    // Fresh cache per puzzle (kept across attempts)
    lineSolveCache = new Map();

    // Initial propagation on fresh grid
    let grid = createGrid(puzzle.height, puzzle.width);
    const fixpoint = solveToFixpoint(grid, puzzle.rowClues, puzzle.colClues);
    let solution: Grid | null = null;

    if (!fixpoint.contradiction && !fixpoint.budgetExhausted) {
      if (isComplete(grid)) {
        if (verifySolution(grid, puzzle.rowClues, puzzle.colClues)) {
          solution = grid.map(row => row.slice());
        }
      } else {
        solution = search(grid, puzzle.rowClues, puzzle.colClues);
      }
    }

    // If no solution found, fall back to best-effort grid from last propagation
    if (!solution) {
      solution = grid.map(row => row.map(c => c === UNKNOWN ? EMPTY : c));
    }

    const outDir = path.join(outputDir, id);
    await fs.mkdir(outDir, { recursive: true });
    const outPath = path.join(outDir, 'solution.txt');
    await fs.writeFile(outPath, gridToString(solution));
  }
}

main().catch(err => {
  console.error(err);
  process.exit(1);
});
