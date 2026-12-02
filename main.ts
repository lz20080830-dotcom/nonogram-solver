// Nonogram solver — self-built entry for make.fun nonogram-solver-01-run-20261202.
//
// Pipeline (all deterministic, all work-counted, no clock reads, no randomness):
//   1. Exact line propagation (forward-backward DP over block placements).
//   2. Log-domain loopy belief propagation with progressive decimation
//      (BP work capped at 65% of a puzzle's budget; aborts early when BP
//      fails to polarise, and freezes 99.99%-certain cells in one batch).
//   3. Exact FP1 probing + Luby-restart DFS.
// Budget: ~500M work units over the whole set, split by remaining unknowns
// after phase 1, with 70% reserved for the four largest puzzles. Every puzzle
// always gets a format-legal output (best partial grid when unsolved).
import { existsSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

// Cell states.
const U = 0; // unknown
const W = 1; // white ('.')
const B = 2; // black ('#')
const NEG = -1e30;

// Total work budget across the whole set (DP cell visits, see work accounting
// in the solver). Calibrated so a fully-consumed budget stays well inside the
// 60 s wall on the grader's sandbox.
const TOTAL_WORK = 500_000_000;

function parseClueLine(line) {
  const t = (line || "").trim();
  if (t === "" || t === "0") return new Int32Array(0);
  const out = [];
  for (const p of t.split(/\s+/)) {
    const v = Number.parseInt(p, 10);
    if (v > 0) out.push(v);
  }
  return Int32Array.from(out);
}

function parsePuzzle(text) {
  const lines = text.split(/\r?\n/);
  let i = 0;
  while (i < lines.length && lines[i].trim() === "") i++;
  const head = lines[i++].trim().split(/\s+/);
  const Wd = Number.parseInt(head[0], 10);
  const Ht = Number.parseInt(head[1], 10);
  const rowClues = new Array(Ht);
  for (let r = 0; r < Ht; r++) rowClues[r] = parseClueLine(lines[i++] || "");
  const colClues = new Array(Wd);
  for (let c = 0; c < Wd; c++) colClues[c] = parseClueLine(lines[i++] || "");
  return { W: Wd, H: Ht, rowClues, colClues };
}

// True when every cell is decided and every row/column clue is satisfied.
function verifyGrid(Wd, Ht, rowClues, colClues, grid) {
  for (let r = 0; r < Ht; r++) {
    const clue = rowClues[r];
    let k = 0, run = 0;
    const base = r * Wd;
    for (let c = 0; c < Wd; c++) {
      const cell = grid[base + c];
      if (cell === B) run++;
      else if (cell === W) {
        if (run > 0) {
          if (k >= clue.length || clue[k] !== run) return false;
          k++; run = 0;
        }
      } else return false;
    }
    if (run > 0) {
      if (k >= clue.length || clue[k] !== run) return false;
      k++;
    }
    if (k !== clue.length) return false;
  }
  for (let c = 0; c < Wd; c++) {
    const clue = colClues[c];
    let k = 0, run = 0;
    for (let r = 0; r < Ht; r++) {
      const cell = grid[r * Wd + c];
      if (cell === B) run++;
      else if (cell === W) {
        if (run > 0) {
          if (k >= clue.length || clue[k] !== run) return false;
          k++; run = 0;
        }
      } else return false;
    }
    if (run > 0) {
      if (k >= clue.length || clue[k] !== run) return false;
      k++;
    }
    if (k !== clue.length) return false;
  }
  return true;
}

function logAdd(a, b) {
  if (a <= NEG * 0.5) return b;
  if (b <= NEG * 0.5) return a;
  return a > b ? a + Math.log1p(Math.exp(b - a)) : b + Math.log1p(Math.exp(a - b));
}

// Small deterministic integer hash used only to vary tie-breaks between
// restarts. Pure function of its inputs: no randomness, no clock.
function mix32(a, b) {
  let x = (Math.imul(a ^ 0x9e3779b9, 0x85ebca6b) ^ Math.imul(b ^ 0xc2b2ae35, 0x27d4eb2d)) | 0;
  x ^= x >>> 15;
  x = Math.imul(x, 0x2c1b3c6d);
  x ^= x >>> 12;
  return x >>> 0;
}

class Solver {
  constructor(puzzle, workBudget) {
    this.W = puzzle.W;
    this.H = puzzle.H;
    this.N = this.W * this.H;
    this.rowClues = puzzle.rowClues;
    this.colClues = puzzle.colClues;
    this.nLines = this.H + this.W;
    this.workBudget = workBudget;
    this.workUsed = 0;
    this.budgetHit = false;

    // Per-line metadata: lines 0..H-1 are rows, H..H+W-1 are columns.
    this.clue = new Array(this.nLines);
    this.len = new Int32Array(this.nLines);
    this.slack = new Int32Array(this.nLines);
    this.minEnd = new Array(this.nLines); // earliest end index after k blocks
    this.totBlack = new Int32Array(this.nLines);
    this.weight = new Int32Array(this.nLines); // learned: bumped on contradiction
    this.weight.fill(1);

    const maxLen = Math.max(this.W, this.H);
    let maxDp = 1;
    for (let i = 0; i < this.nLines; i++) {
      const isRow = i < this.H;
      const cl = isRow ? puzzle.rowClues[i] : puzzle.colClues[i - this.H];
      const L = isRow ? this.W : this.H;
      const K = cl.length;
      this.clue[i] = cl;
      this.len[i] = L;
      const ends = new Int32Array(K + 1);
      let acc = 0, sum = 0;
      for (let b = 0; b < K; b++) {
        ends[b] = acc;
        acc += cl[b] + 1;
        sum += cl[b];
      }
      ends[K] = acc;
      this.minEnd[i] = ends;
      this.totBlack[i] = sum;
      const sl = L + 1 - acc;
      this.slack[i] = sl;
      if (sl >= 0) {
        const dp = (K + 1) * (sl + 1);
        if (dp > maxDp) maxDp = dp;
      }
    }

    // Scratch for the exact line DP.
    this.st = new Uint8Array(maxLen + 1);
    this.prefW = new Int32Array(maxLen + 2);
    this.canW = new Uint8Array(maxLen + 1);
    this.diffB = new Int32Array(maxLen + 2);
    this.fwd = new Uint8Array(maxDp);
    this.bwd = new Uint8Array(maxDp);
    // Scratch for log-domain BP.
    this.bpFwd = new Float64Array(maxDp);
    this.bpBwd = new Float64Array(maxDp);
    this.logW = new Float64Array(maxLen + 2);
    this.logB = new Float64Array(maxLen + 2);
    this.prefLogB = new Float64Array(maxLen + 2);
    this.prefForcedW = new Int32Array(maxLen + 2);
    this.pWhite = new Float64Array(maxLen + 1);
    this.pIn = new Float64Array(maxLen);
    this.pOut = new Float64Array(maxLen);
    this.msgR = new Float64Array(this.N); // row -> column message, P(black)
    this.msgC = new Float64Array(this.N); // column -> row message, P(black)
    this.cand = new Uint8Array(this.N);
    // Propagation queue (FIFO, deterministic order).
    this.inQ = new Uint8Array(this.nLines);
    this.queue = new Int32Array(this.nLines + 4);
    this.qHead = 0;
    this.qTail = 0;
    // Fallback / solution state.
    this.best = new Uint8Array(this.N);
    this.best.fill(U);
    this.bestDecided = -1;
    this.solved = null;
    // Probing scratch.
    this.gB = new Uint8Array(this.N);
    this.gW = new Uint8Array(this.N);
    this.mB = new Int32Array(this.nLines * 2);
    this.mW = new Int32Array(this.nLines * 2);
    this.candCell = new Int32Array(this.N);
    this.candScore = new Int32Array(this.N);
    this.rowScore = new Int32Array(this.H);
    this.colScore = new Int32Array(this.W);
    this.conflicts = 0;
    this.restartLimit = 0;
    this.restarted = false;
  }

  enqueue(li) {
    if (this.inQ[li]) return;
    this.inQ[li] = 1;
    this.queue[this.qTail] = li;
    this.qTail = (this.qTail + 1) % this.queue.length;
  }

  dequeue() {
    const li = this.queue[this.qHead];
    this.inQ[li] = 0;
    this.qHead = (this.qHead + 1) % this.queue.length;
    return li;
  }

  clearQueue() {
    let i = this.qHead;
    while (i !== this.qTail) {
      this.inQ[this.queue[i]] = 0;
      i = (i + 1) % this.queue.length;
    }
    this.qHead = this.qTail = 0;
  }

  // Cost heuristic: most-constrained lines first (only used for ordering).
  lineCost(li, unk) {
    const u = unk[li];
    if (u === 0) return -1000000;
    return u * 4 + this.slack[li] * 2 + this.clue[li].length;
  }

  // Exact line step. meta layout: unk[0..nLines), blk[nLines..2*nLines).
  // Returns changed cell count, or -1 on contradiction. Applies deductions
  // to grid/meta and enqueues the crossing lines.
  solveLine(li, grid, meta) {
    const H = this.H, Wd = this.W, nL = this.nLines;
    const isRow = li < H;
    const L = isRow ? Wd : H;
    const cl = this.clue[li];
    const K = cl.length;
    const sl = this.slack[li];
    if (sl < 0) return -1;
    const unk = meta[li];
    const blk = meta[nL + li];
    const tot = this.totBlack[li];
    if (blk > tot || blk + unk < tot) return -1;

    const st = this.st;
    if (isRow) {
      const base = li * Wd;
      for (let i = 0; i < L; i++) st[i] = grid[base + i];
    } else {
      const c = li - H;
      for (let i = 0; i < L; i++) st[i] = grid[i * Wd + c];
    }

    // Fast path: no blocks, or all blacks already placed -> rest white.
    if (K === 0 || blk === tot) {
      this.workUsed += L;
      let changed = 0;
      for (let i = 0; i < L; i++) {
        if (st[i] === U) { st[i] = W; changed++; }
        else if (K === 0 && st[i] === B) return -1;
      }
      if (K > 0) {
        let b = 0, run = 0;
        for (let i = 0; i < L; i++) {
          if (st[i] === B) run++;
          else if (run > 0) {
            if (b >= K || cl[b] !== run) return -1;
            b++; run = 0;
          }
        }
        if (run > 0) {
          if (b >= K || cl[b] !== run) return -1;
          b++;
        }
        if (b !== K) return -1;
      }
      if (changed > 0 && !this.commitLine(li, isRow, L, st, grid, meta)) return -1;
      return changed;
    }

    // Fast path: every unknown must be black.
    if (blk + unk === tot) {
      this.workUsed += L;
      let changed = 0;
      for (let i = 0; i < L; i++) {
        if (st[i] === U) { st[i] = B; changed++; }
      }
      let b = 0, run = 0;
      for (let i = 0; i < L; i++) {
        if (st[i] === B) run++;
        else if (run > 0) {
          if (b >= K || cl[b] !== run) return -1;
          b++; run = 0;
        }
      }
      if (run > 0) {
        if (b >= K || cl[b] !== run) return -1;
        b++;
      }
      if (b !== K) return -1;
      if (changed > 0 && !this.commitLine(li, isRow, L, st, grid, meta)) return -1;
      return changed;
    }

    // Fast path: zero slack -> the placement is unique.
    if (sl === 0) {
      this.workUsed += L;
      let pos = 0, changed = 0;
      for (let b = 0; b < K; b++) {
        const len = cl[b];
        for (let t = 0; t < len; t++, pos++) {
          if (st[pos] === W) return -1;
          if (st[pos] === U) { st[pos] = B; changed++; }
        }
        if (pos < L) {
          if (st[pos] === B) return -1;
          if (st[pos] === U) { st[pos] = W; changed++; }
          pos++;
        }
      }
      if (changed > 0 && !this.commitLine(li, isRow, L, st, grid, meta)) return -1;
      return changed;
    }

    // General DP: fwd[k][s] = first k blocks placeable ending at minEnd[k]+s.
    st[L] = W; // virtual trailing separator
    const prefW = this.prefW;
    prefW[0] = 0;
    for (let i = 0; i <= L; i++) prefW[i + 1] = prefW[i] + (st[i] === W ? 1 : 0);

    const stride = sl + 1;
    const dpSize = (K + 1) * stride;
    this.workUsed += dpSize;

    const ends = this.minEnd[li];
    const fwd = this.fwd;
    fwd[0] = 1;
    for (let s = 1; s <= sl; s++) fwd[s] = (fwd[s - 1] && st[s - 1] !== B) ? 1 : 0;
    for (let k = 1; k <= K; k++) {
      const len = cl[k - 1];
      const baseEnd = ends[k];
      const ro = k * stride;
      const po = ro - stride;
      let prev = 0;
      for (let s = 0; s <= sl; s++) {
        const j = baseEnd + s;
        let ok = 0;
        if (st[j - 1] !== B) {
          if (prev) ok = 1;
          else if (fwd[po + s]) {
            const p = j - 1 - len;
            if (prefW[p + len] === prefW[p]) ok = 1;
          }
        }
        fwd[ro + s] = ok;
        prev = ok;
      }
    }
    if (!fwd[K * stride + sl]) return -1;

    // Backward reachability; marks every cell that can be white in some
    // placement (canW) and black intervals (diffB).
    const bwd = this.bwd;
    bwd.fill(0, 0, dpSize);
    bwd[K * stride + sl] = 1;
    const canW = this.canW;
    const diffB = this.diffB;
    canW.fill(0, 0, L + 1);
    diffB.fill(0, 0, L + 1);
    for (let k = K; k >= 0; k--) {
      const ro = k * stride;
      const baseEnd = ends[k];
      const len = k > 0 ? cl[k - 1] : 0;
      const po = ro - stride;
      for (let s = sl; s >= 0; s--) {
        if (!bwd[ro + s]) continue;
        const j = baseEnd + s;
        if (j === 0) continue;
        const sep = j - 1;
        if (st[sep] === B) continue;
        if (s > 0 && fwd[ro + s - 1]) {
          bwd[ro + s - 1] = 1;
          canW[sep] = 1;
        }
        if (k > 0 && fwd[po + s]) {
          const p = sep - len;
          if (prefW[p + len] === prefW[p]) {
            bwd[po + s] = 1;
            canW[sep] = 1;
            diffB[p]++;
            diffB[sep]--;
          }
        }
      }
    }

    let changed = 0, runB = 0;
    for (let i = 0; i < L; i++) {
      runB += diffB[i];
      const wOk = canW[i] !== 0, bOk = runB > 0;
      let ns;
      if (wOk && bOk) ns = U; // still undecided
      else if (wOk) ns = W;
      else if (bOk) ns = B;
      else return -1;
      if (ns !== st[i]) { st[i] = ns; changed++; }
    }
    if (changed > 0 && !this.commitLine(li, isRow, L, st, grid, meta)) return -1;
    return changed;
  }

  // Write a solved line back into the grid; update meta and enqueue
  // crossing lines. Returns false on a black-count contradiction.
  commitLine(li, isRow, L, st, grid, meta) {
    const H = this.H, W = this.W, nL = this.nLines;
    const tot = this.totBlack;
    if (isRow) {
      const r = li;
      const base = r * W;
      for (let c = 0; c < L; c++) {
        const idx = base + c;
        const nv = st[c];
        if (grid[idx] !== nv) {
          grid[idx] = nv;
          meta[r]--;
          const cl2 = H + c;
          meta[cl2]--;
          if (nv === B) {
            meta[nL + r]++;
            meta[nL + cl2]++;
          }
          if (meta[nL + cl2] > tot[cl2] || meta[nL + cl2] + meta[cl2] < tot[cl2]) return false;
          this.enqueue(cl2);
        }
      }
    } else {
      const c = li - H;
      for (let r = 0; r < L; r++) {
        const idx = r * W + c;
        const nv = st[r];
        if (grid[idx] !== nv) {
          grid[idx] = nv;
          meta[r]--;
          meta[li]--;
          if (nv === B) {
            meta[nL + r]++;
            meta[nL + li]++;
          }
          if (meta[nL + r] > tot[r] || meta[nL + r] + meta[r] < tot[r]) return false;
          this.enqueue(r);
        }
      }
    }
    return true;
  }

  // Propagate the queue to a fixed point. Returns total changed, or -1.
  propagate(grid, meta) {
    let total = 0;
    while (this.qHead !== this.qTail) {
      if (this.workUsed >= this.workBudget) {
        this.budgetHit = true;
        this.clearQueue();
        return total;
      }
      const li = this.dequeue();
      const res = this.solveLine(li, grid, meta);
      if (res < 0) {
        this.weight[li]++;
        this.clearQueue();
        return -1;
      }
      total += res;
    }
    return total;
  }

  setCell(cell, val, grid, meta) {
    const W = this.W, H = this.H, nL = this.nLines;
    const r = (cell / W) | 0;
    const c = cell - r * W;
    const cl = H + c;
    grid[cell] = val;
    meta[r]--;
    meta[cl]--;
    if (val === B) {
      meta[nL + r]++;
      meta[nL + cl]++;
    }
    const tot = this.totBlack;
    if (meta[nL + r] > tot[r] || meta[nL + r] + meta[r] < tot[r] ||
        meta[nL + cl] > tot[cl] || meta[nL + cl] + meta[cl] < tot[cl]) return -1;
    this.enqueue(r);
    this.enqueue(cl);
    const res = this.propagate(grid, meta);
    return res < 0 ? -1 : res + 1;
  }

  unknowns(meta) {
    let t = 0;
    for (let r = 0; r < this.H; r++) t += meta[r];
    return t;
  }

  recordBest(grid, meta) {
    const decided = this.N - this.unknowns(meta);
    if (decided > this.bestDecided) {
      this.bestDecided = decided;
      this.best.set(grid);
    }
  }

  // Log-domain forward-backward marginals P(cell = black) for one line, given
  // the incoming per-cell priors from the crossing direction. Returns false
  // when no placement is consistent with the current cell states.
  lineMarginals(li, pIn, out) {
    const L = this.len[li];
    const cl = this.clue[li];
    const K = cl.length;
    const sl = this.slack[li];
    const st = this.st;
    if (K === 0) {
      this.workUsed += L * 2;
      for (let i = 0; i < L; i++) {
        if (st[i] === B) return false;
        out[i] = 0;
      }
      return true;
    }
    const logW = this.logW, logB = this.logB;
    const prefLogB = this.prefLogB, prefFW = this.prefForcedW;
    for (let i = 0; i < L; i++) {
      const s = st[i];
      if (s === W) { logW[i] = 0; logB[i] = NEG; }
      else if (s === B) { logW[i] = NEG; logB[i] = 0; }
      else {
        let p = pIn[i];
        if (p < 1e-6) p = 1e-6;
        if (p > 1 - 1e-6) p = 1 - 1e-6;
        logB[i] = Math.log(p);
        logW[i] = Math.log(1 - p);
      }
    }
    logW[L] = 0;
    logB[L] = NEG;
    prefLogB[0] = 0;
    prefFW[0] = 0;
    for (let i = 0; i <= L; i++) {
      prefLogB[i + 1] = prefLogB[i] + (logB[i] <= NEG * 0.5 ? 0 : logB[i]);
      prefFW[i + 1] = prefFW[i] + (st[i] === W ? 1 : 0);
    }
    const stride = sl + 1;
    const dpSize = (K + 1) * stride;
    this.workUsed += dpSize * 6;
    const ends = this.minEnd[li];
    const fwd = this.bpFwd, bwd = this.bpBwd;
    fwd.fill(NEG, 0, dpSize);
    bwd.fill(NEG, 0, dpSize);
    fwd[0] = 0;
    for (let s = 1; s <= sl; s++) {
      if (fwd[s - 1] > NEG * 0.5 && logW[s - 1] > NEG * 0.5) fwd[s] = fwd[s - 1] + logW[s - 1];
    }
    for (let k = 1; k <= K; k++) {
      const len = cl[k - 1];
      const baseEnd = ends[k];
      const ro = k * stride, po = ro - stride;
      for (let s = 0; s <= sl; s++) {
        const j = baseEnd + s;
        const sep = j - 1;
        if (logW[sep] <= NEG * 0.5) continue;
        let v = NEG;
        if (s > 0 && fwd[ro + s - 1] > NEG * 0.5) v = fwd[ro + s - 1] + logW[sep];
        if (fwd[po + s] > NEG * 0.5) {
          const p = sep - len;
          if (prefFW[sep] === prefFW[p]) {
            v = logAdd(v, fwd[po + s] + (prefLogB[sep] - prefLogB[p]) + logW[sep]);
          }
        }
        fwd[ro + s] = v;
      }
    }
    const logZ = fwd[K * stride + sl];
    if (logZ <= NEG * 0.5) return false;
    bwd[K * stride + sl] = 0;
    for (let k = K; k >= 0; k--) {
      const ro = k * stride;
      const baseEnd = ends[k];
      const len = k > 0 ? cl[k - 1] : 0;
      const po = ro - stride;
      for (let s = sl; s >= 0; s--) {
        const bv = bwd[ro + s];
        if (bv <= NEG * 0.5) continue;
        const j = baseEnd + s;
        if (j === 0) continue;
        const sep = j - 1;
        if (logW[sep] <= NEG * 0.5) continue;
        if (s > 0 && fwd[ro + s - 1] > NEG * 0.5) {
          bwd[ro + s - 1] = logAdd(bwd[ro + s - 1], bv + logW[sep]);
        }
        if (k > 0 && fwd[po + s] > NEG * 0.5) {
          const p = sep - len;
          if (prefFW[sep] === prefFW[p]) {
            bwd[po + s] = logAdd(bwd[po + s], bv + (prefLogB[sep] - prefLogB[p]) + logW[sep]);
          }
        }
      }
    }
    const pWhite = this.pWhite;
    pWhite.fill(0, 0, L + 1);
    for (let k = 0; k <= K; k++) {
      const ro = k * stride;
      const baseEnd = ends[k];
      for (let s = 0; s <= sl; s++) {
        const j = baseEnd + s;
        if (j === 0 || j > L) continue;
        const fv = fwd[ro + s], bv = bwd[ro + s];
        if (fv > NEG * 0.5 && bv > NEG * 0.5) pWhite[j - 1] += Math.exp(fv + bv - logZ);
      }
    }
    for (let i = 0; i < L; i++) {
      let pw = pWhite[i];
      if (pw < 0) pw = 0;
      if (pw > 1) pw = 1;
      out[i] = 1 - pw;
    }
    return true;
  }

  // One BP sweep over all rows then all columns (or the reverse order).
  // Updates the crossing messages with damping. Returns "ok" | "budget" |
  // "contradiction" | "solved".
  bpSweep(grid, meta, damp, colFirst, bpLimit) {
    const Wd = this.W, H = this.H;
    const msgR = this.msgR, msgC = this.msgC;
    const st = this.st, pIn = this.pIn, out = this.pOut;
    const doRows = () => {
      for (let r = 0; r < H; r++) {
        if (meta[r] === 0) continue;
        if (this.workUsed >= bpLimit || this.workUsed >= this.workBudget) return "budget";
        const base = r * Wd;
        for (let c = 0; c < Wd; c++) {
          const idx = base + c;
          const s = grid[idx];
          st[c] = s;
          pIn[c] = s === U ? msgC[idx] : s === B ? 1 : 0;
        }
        if (!this.lineMarginals(r, pIn, out)) return "contradiction";
        for (let c = 0; c < Wd; c++) {
          const idx = base + c;
          if (grid[idx] !== U) continue;
          let post = out[c];
          if (post < 1e-6) post = 1e-6;
          if (post > 1 - 1e-6) post = 1 - 1e-6;
          let inc = pIn[c];
          if (inc < 1e-6) inc = 1e-6;
          if (inc > 1 - 1e-6) inc = 1 - 1e-6;
          const num = post * (1 - inc);
          const den = num + (1 - post) * inc;
          const ext = den > 0 ? num / den : 0.5;
          msgR[idx] = damp * msgR[idx] + (1 - damp) * ext;
        }
      }
      return "ok";
    };
    const doCols = () => {
      for (let c = 0; c < Wd; c++) {
        if (meta[H + c] === 0) continue;
        if (this.workUsed >= bpLimit || this.workUsed >= this.workBudget) return "budget";
        for (let r = 0; r < H; r++) {
          const idx = r * Wd + c;
          const s = grid[idx];
          st[r] = s;
          pIn[r] = s === U ? msgR[idx] : s === B ? 1 : 0;
        }
        if (!this.lineMarginals(H + c, pIn, out)) return "contradiction";
        for (let r = 0; r < H; r++) {
          const idx = r * Wd + c;
          if (grid[idx] !== U) continue;
          let post = out[r];
          if (post < 1e-6) post = 1e-6;
          if (post > 1 - 1e-6) post = 1 - 1e-6;
          let inc = pIn[r];
          if (inc < 1e-6) inc = 1e-6;
          if (inc > 1 - 1e-6) inc = 1 - 1e-6;
          const num = post * (1 - inc);
          const den = num + (1 - post) * inc;
          const ext = den > 0 ? num / den : 0.5;
          msgC[idx] = damp * msgC[idx] + (1 - damp) * ext;
        }
      }
      return "ok";
    };
    const s1 = colFirst ? doCols() : doRows();
    if (s1 !== "ok") return s1;
    const s2 = colFirst ? doRows() : doCols();
    if (s2 !== "ok") return s2;
    // Candidate grid from the combined beliefs; a full match ends the solve.
    for (let i = 0; i < this.N; i++) {
      if (grid[i] !== U) this.cand[i] = grid[i];
      else {
        const a = msgR[i], b = msgC[i];
        const num = a * b;
        const den = num + (1 - a) * (1 - b);
        this.cand[i] = (den > 0 ? num / den : 0.5) >= 0.5 ? B : W;
      }
    }
    if (verifyGrid(Wd, H, this.rowClues, this.colClues, this.cand)) {
      this.solved = this.cand.slice();
      return "solved";
    }
    return "ok";
  }

  belief(i) {
    const a = this.msgR[i], b = this.msgC[i];
    const num = a * b;
    const den = num + (1 - a) * (1 - b);
    return den > 0 ? num / den : 0.5;
  }

  // Batch-freeze every cell whose belief is at least `thresh` away from 0.5,
  // most confident first, with exact propagation after each set. If the
  // remaining unknowns fit the endgame cap, hand off to DFS at once.
  tryFreeze(rootGrid, rootMeta, thresh, endgameCap) {
    const grid = rootGrid.slice();
    const meta = rootMeta.slice();
    const ranked = [];
    for (let i = 0; i < this.N; i++) {
      if (grid[i] !== U) continue;
      const conf = Math.abs(this.belief(i) - 0.5);
      if (conf >= thresh) ranked.push({ idx: i, conf, val: this.belief(i) >= 0.5 ? B : W });
    }
    if (ranked.length === 0) return false;
    ranked.sort((x, y) => y.conf - x.conf || x.idx - y.idx);
    for (let i = 0; i < ranked.length; i++) {
      const { idx, val } = ranked[i];
      if (grid[idx] !== U) continue;
      const gBak = grid.slice();
      const mBak = meta.slice();
      const res = this.setCell(idx, val, grid, meta);
      if (this.budgetHit) return false;
      if (res < 0) {
        // A "certain" cell contradicted: revert it and stop freezing.
        grid.set(gBak);
        meta.set(mBak);
        break;
      }
    }
    const rem = this.unknowns(meta);
    this.recordBest(grid, meta);
    if (rem === 0) {
      if (verifyGrid(this.W, this.H, this.rowClues, this.colClues, grid)) {
        this.solved = grid.slice();
        return true;
      }
      return false;
    }
    if (rem <= endgameCap) {
      this.conflicts = 0;
      this.restarted = false;
      this.restartLimit = 450;
      if (this.dfs(grid.slice(), meta.slice(), 0, 0) && this.solved) return true;
    }
    return false;
  }

  // BP-guided decimation: alternate BP sweeps with confidence-batch freezes.
  // Aborts BP early when the first sweep fails to polarise (>=2% of unknown
  // cells at |bel-0.5| >= 0.49 is required to keep going).
  tryDecimate(rootGrid, rootMeta, cfg, bpLimit) {
    const grid = rootGrid.slice();
    const meta = rootMeta.slice();
    this.msgR.fill(0.5);
    this.msgC.fill(0.5);
    for (let step = 0; step < 15; step++) {
      if (this.workUsed >= bpLimit || this.workUsed >= this.workBudget) return false;
      let rem = this.unknowns(meta);
      if (rem === 0) {
        if (verifyGrid(this.W, this.H, this.rowClues, this.colClues, grid)) {
          this.solved = grid.slice();
          return true;
        }
        return false;
      }
      const iters = step === 0 ? cfg.initIters : cfg.stepIters;
      let st = "ok";
      for (let it = 0; it < iters; it++) {
        st = this.bpSweep(grid, meta, cfg.damp, cfg.colFirst, bpLimit);
        if (st !== "ok") break;
      }
      if (st === "solved") return true;
      if (st === "contradiction" || st === "budget") return false;
      // After the first sweep, try the 99.99% batch freeze immediately.
      if (step === 0) {
        if (this.tryFreeze(grid, meta, 0.4999, 420)) return true;
        if (this.budgetHit || this.workUsed >= bpLimit) return false;
      }
      rem = this.unknowns(meta);
      if (rem <= cfg.endgameThresh) {
        this.conflicts = 0;
        this.restarted = false;
        this.restartLimit = 450;
        if (this.dfs(grid.slice(), meta.slice(), 0, 0) && this.solved) return true;
        return false;
      }
      const ranked = [];
      let sharp = 0;
      for (let i = 0; i < this.N; i++) {
        if (grid[i] !== U) continue;
        const bel = this.belief(i);
        const conf = Math.abs(bel - 0.5);
        if (conf >= 0.49) sharp++;
        ranked.push({ idx: i, conf, val: bel >= 0.5 ? B : W });
      }
      if (step === 0 && sharp * 50 < ranked.length) return false; // not polarised
      ranked.sort((x, y) => y.conf - x.conf || x.idx - y.idx);
      const target = Math.max(1, Math.min(cfg.maxBatch, Math.floor(ranked.length * cfg.batchFrac)));
      let fixed = 0;
      for (let i = 0; i < ranked.length && fixed < target; i++) {
        const { idx, val, conf } = ranked[i];
        if (grid[idx] !== U) continue;
        if (fixed > 0 && conf < cfg.minConf) break;
        const gBak = grid.slice();
        const mBak = meta.slice();
        const res = this.setCell(idx, val, grid, meta);
        if (this.budgetHit) return false;
        if (res < 0) {
          grid.set(gBak);
          meta.set(mBak);
          const opp = val === B ? W : B;
          if (this.setCell(idx, opp, grid, meta) < 0) return false;
          if (this.budgetHit) return false;
        }
        fixed++;
        this.recordBest(grid, meta);
        if (this.unknowns(meta) === 0) {
          if (verifyGrid(this.W, this.H, this.rowClues, this.colClues, grid)) {
            this.solved = grid.slice();
            return true;
          }
          return false;
        }
      }
    }
    return false;
  }

  // Rank unknown cells for probing: tight lines first, then cells next to
  // decided neighbours. Returns how many candidates were kept (top-k by
  // score, ties broken by cell index; small deterministic jitter per restart
  // at shallow depth so restarts diversify).
  selectCandidates(grid, meta, maxC, restartId, depth) {
    const H = this.H, W = this.W;
    const lw = this.weight, sl = this.slack;
    const cells = this.candCell, scores = this.candScore;
    const rs = this.rowScore, cs = this.colScore;
    for (let r = 0; r < H; r++) {
      const u = meta[r];
      rs[r] = u === 0 ? 0 : ((1200 / (u + 2)) | 0) + ((400 / (sl[r] + 2)) | 0) + lw[r] * 12;
    }
    for (let c = 0; c < W; c++) {
      const u = meta[H + c];
      cs[c] = u === 0 ? 0 : ((1200 / (u + 2)) | 0) + ((400 / (sl[H + c] + 2)) | 0) + lw[H + c] * 12;
    }
    const jitter = restartId >= 2 && depth <= 2;
    let count = 0;
    for (let r = 0; r < H; r++) {
      if (meta[r] === 0) continue;
      const base = r * W;
      for (let c = 0; c < W; c++) {
        const idx = base + c;
        if (grid[idx] !== U) continue;
        let sc = rs[r] + cs[c];
        if (r === 0 || r === H - 1) sc += 40;
        else {
          if (grid[idx - W] !== U) sc += grid[idx - W] === B ? 90 : 45;
          if (grid[idx + W] !== U) sc += grid[idx + W] === B ? 90 : 45;
        }
        if (c === 0 || c === W - 1) sc += 40;
        else {
          if (grid[idx - 1] !== U) sc += grid[idx - 1] === B ? 90 : 45;
          if (grid[idx + 1] !== U) sc += grid[idx + 1] === B ? 90 : 45;
        }
        if (jitter) sc += mix32(restartId * 29 + depth, idx) & 127;
        cells[count] = idx;
        scores[count] = sc;
        count++;
      }
    }
    const k = count < maxC ? count : maxC;
    for (let i = 0; i < k; i++) {
      let best = i, bestSc = scores[i], bestCell = cells[i];
      for (let j = i + 1; j < count; j++) {
        const sc = scores[j];
        if (sc > bestSc || (sc === bestSc && cells[j] < bestCell)) {
          best = j; bestSc = sc; bestCell = cells[j];
        }
      }
      if (best !== i) {
        cells[best] = cells[i]; scores[best] = scores[i];
        cells[i] = bestCell; scores[i] = bestSc;
      }
    }
    return k;
  }

  // FP1 probing: try both values for the best candidates, force what both
  // branches agree on, and otherwise return the best branch to explore.
  probe(grid, meta, depth, restartId) {
    const N = this.N, H = this.H, Wd = this.W, nL = this.nLines;
    const maxC = depth === 0 ? 28 : depth <= 3 ? 14 : depth <= 8 ? 8 : 5;
    const maxRounds = depth === 0 ? 12 : 3;
    const gB = this.gB, gW = this.gW, mB = this.mB, mW = this.mW;
    for (let round = 0; round < maxRounds; round++) {
      if (this.workUsed >= this.workBudget) { this.budgetHit = true; return { status: "budget" }; }
      if (this.unknowns(meta) === 0) return { status: "solved" };
      const k = this.selectCandidates(grid, meta, maxC, restartId, depth);
      if (k === 0) return { status: "solved" };
      let bestCell = this.candCell[0];
      let bestScore = -1, bestFirst = B, bestSecond = W;
      let g1 = null, m1 = null, g2 = null, m2 = null;
      let forcedAny = false;
      for (let i = 0; i < k; i++) {
        if (this.workUsed >= this.workBudget) { this.budgetHit = true; return { status: "budget" }; }
        const cell = this.candCell[i];
        if (grid[cell] !== U) continue;
        gB.set(grid); mB.set(meta);
        const gainB = this.setCell(cell, B, gB, mB);
        if (this.budgetHit) return { status: "budget" };
        if (gainB < 0) {
          if (this.setCell(cell, W, grid, meta) < 0) return { status: "contradiction" };
          forcedAny = true;
          if (this.unknowns(meta) === 0) return { status: "solved" };
          continue;
        }
        if (this.unknowns(mB) === 0) { grid.set(gB); meta.set(mB); return { status: "solved" }; }
        gW.set(grid); mW.set(meta);
        const gainW = this.setCell(cell, W, gW, mW);
        if (this.budgetHit) return { status: "budget" };
        if (gainW < 0) {
          grid.set(gB); meta.set(mB);
          forcedAny = true;
          continue;
        }
        if (this.unknowns(mW) === 0) { grid.set(gW); meta.set(mW); return { status: "solved" }; }
        let inter = 0;
        for (let idx = 0; idx < N; idx++) {
          if (grid[idx] === U) {
            const merged = gB[idx] === gW[idx] ? gB[idx] : U;
            if (merged !== U) {
              grid[idx] = merged;
              const r = (idx / Wd) | 0, c = idx - r * Wd;
              meta[r]--; meta[H + c]--;
              if (merged === B) { meta[nL + r]++; meta[nL + H + c]++; }
              this.enqueue(r);
              this.enqueue(H + c);
              inter++;
            }
          }
        }
        if (inter > 0) {
          if (this.propagate(grid, meta) < 0) return { status: "contradiction" };
          forcedAny = true;
          if (this.unknowns(meta) === 0) return { status: "solved" };
          continue;
        }
        const minG = gainB < gainW ? gainB : gainW;
        const maxG = gainB > gainW ? gainB : gainW;
        const score = (minG + 1) * (maxG + 2) + minG * 4;
        if (score > bestScore) {
          bestScore = score;
          bestCell = cell;
          const preferB = gainB >= gainW;
          const flip = depth === 0 && (restartId & 1) === 1;
          bestFirst = preferB !== flip ? B : W;
          bestSecond = bestFirst === B ? W : B;
          if (!g1) {
            g1 = new Uint8Array(N); m1 = new Int32Array(nL * 2);
            g2 = new Uint8Array(N); m2 = new Int32Array(nL * 2);
          }
          if (bestFirst === B) {
            g1.set(gB); m1.set(mB); g2.set(gW); m2.set(mW);
          } else {
            g1.set(gW); m1.set(mW); g2.set(gB); m2.set(mB);
          }
        }
      }
      if (!forcedAny) {
        return { status: "branch", cell: bestCell, first: bestFirst, second: bestSecond, g1, m1, g2, m2 };
      }
    }
    const k = this.selectCandidates(grid, meta, 1, restartId, depth);
    if (k === 0) return { status: "solved" };
    const cell = this.candCell[0];
    const first = (restartId & 1) === 0 ? B : W;
    return { status: "branch", cell, first, second: first === B ? W : B };
  }

  dfs(grid, meta, depth, restartId) {
    if (this.budgetHit || this.workUsed >= this.workBudget) { this.budgetHit = true; return false; }
    if (this.conflicts >= this.restartLimit) { this.restarted = true; return false; }
    if (this.unknowns(meta) === 0) { this.solved = grid.slice(); return true; }
    this.recordBest(grid, meta);
    const dec = this.probe(grid, meta, depth, restartId);
    if (dec.status === "solved") { this.solved = grid.slice(); return true; }
    if (dec.status === "contradiction") { this.conflicts++; return false; }
    if (dec.status === "budget") return false;
    if (dec.g1) {
      if (this.dfs(dec.g1, dec.m1, depth + 1, restartId)) return true;
      if (this.budgetHit || this.restarted) return false;
      return this.dfs(dec.g2, dec.m2, depth + 1, restartId);
    }
    const g1 = grid.slice();
    const m1 = meta.slice();
    if (this.setCell(dec.cell, dec.first, g1, m1) >= 0) {
      if (this.unknowns(m1) === 0) { this.solved = g1; return true; }
      if (this.dfs(g1, m1, depth + 1, restartId)) return true;
      if (this.budgetHit || this.restarted) return false;
    } else {
      this.conflicts++;
      if (this.conflicts >= this.restartLimit) { this.restarted = true; return false; }
    }
    if (this.setCell(dec.cell, dec.second, grid, meta) >= 0) {
      if (this.unknowns(meta) === 0) { this.solved = grid.slice(); return true; }
      return this.dfs(grid, meta, depth + 1, restartId);
    }
    this.conflicts++;
    return false;
  }

  // Phase 1 only: exact propagation to a fixed point. Returns -1 on
  // contradiction, else the remaining unknown count. The caller keeps the
  // solver alive and raises workBudget before calling solve().
  phase1() {
    const grid = new Uint8Array(this.N);
    grid.fill(U);
    const meta = new Int32Array(this.nLines * 2);
    for (let r = 0; r < this.H; r++) meta[r] = this.W;
    for (let c = 0; c < this.W; c++) meta[this.H + c] = this.H;
    for (let i = 0; i < this.nLines; i++) this.enqueue(i);
    if (this.propagate(grid, meta) < 0) {
      this.phase1Grid = grid;
      this.phase1Meta = meta;
      return -1;
    }
    this.recordBest(grid, meta);
    this.phase1Grid = grid;
    this.phase1Meta = meta;
    return this.unknowns(meta);
  }

  solve() {
    const grid = this.phase1Grid;
    const meta = this.phase1Meta;
    const initUnk = this.unknowns(meta);
    if (initUnk === 0) return { solved: true, grid, workUsed: this.workUsed };
    const rootGrid = grid.slice();
    const rootMeta = meta.slice();
    // Phase 2: BP decimation, capped at 65% of this puzzle's budget, so the
    // exact search below always keeps at least 35% in reserve.
    if (initUnk > 120) {
      const bpLimit = Math.floor(this.workBudget * 0.65);
      const schedules = [
        { initIters: 55, stepIters: 12, damp: 0.50, colFirst: false, maxBatch: 24, batchFrac: 0.04, minConf: 0.48, endgameThresh: 360 },
        { initIters: 75, stepIters: 16, damp: 0.65, colFirst: true, maxBatch: 10, batchFrac: 0.02, minConf: 0.495, endgameThresh: 380 },
        { initIters: 65, stepIters: 14, damp: 0.40, colFirst: true, maxBatch: 6, batchFrac: 0.015, minConf: 0.495, endgameThresh: 400 },
        { initIters: 90, stepIters: 18, damp: 0.72, colFirst: false, maxBatch: 4, batchFrac: 0.01, minConf: 0.498, endgameThresh: 420 },
      ];
      for (let s = 0; s < schedules.length; s++) {
        if (this.workUsed >= bpLimit || this.workUsed >= this.workBudget) break;
        this.budgetHit = false;
        if (this.tryDecimate(rootGrid, rootMeta, schedules[s], bpLimit) && this.solved) {
          return { solved: true, grid: this.solved, workUsed: this.workUsed };
        }
      }
      this.budgetHit = false;
    }
    // Phase 3: exact FP1-probing DFS with Luby restarts.
    const luby = (i) => {
      let size = 1, seq = 0;
      while (size < i + 1) { seq++; size = 2 * size + 1; }
      while (size - 1 !== i) { size = (size - 1) >> 1; seq--; i %= size; }
      return 1 << seq;
    };
    let restartId = 0;
    while (!this.budgetHit && this.workUsed < this.workBudget) {
      this.conflicts = 0;
      this.restarted = false;
      this.restartLimit = 28 * luby(restartId + 1);
      const curGrid = rootGrid.slice();
      const curMeta = rootMeta.slice();
      if (this.dfs(curGrid, curMeta, 0, restartId) && this.solved) {
        return { solved: true, grid: this.solved, workUsed: this.workUsed };
      }
      if (!this.restarted && !this.budgetHit) break;
      restartId++;
    }
    return { solved: false, grid: this.best, workUsed: this.workUsed };
  }
}

function formatGrid(Wd, Ht, grid) {
  const lines = new Array(Ht);
  for (let r = 0; r < Ht; r++) {
    let row = "";
    const base = r * Wd;
    for (let c = 0; c < Wd; c++) row += grid[base + c] === B ? "#" : ".";
    lines[r] = row;
  }
  return lines.join("\n") + "\n";
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || "/input";
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || "/output";
  const ids = readdirSync(inputDir, { withFileTypes: true })
    .filter((d) => d.isDirectory() && existsSync(join(inputDir, d.name, "puzzle.txt")))
    .map((d) => d.name)
    .sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));

  const items = ids.map((id) => {
    const puzzle = parsePuzzle(readFileSync(join(inputDir, id, "puzzle.txt"), "utf8"));
    return { id, puzzle, area: puzzle.W * puzzle.H };
  });
  // Smallest first inside each group so unused budget rolls to harder puzzles.
  const byArea = items.slice().sort((a, b) => a.area - b.area || (a.id < b.id ? -1 : 1));
  const bigSet = new Set(byArea.slice(-4).map((x) => x.id));

  // Phase 1 for every puzzle with a small probe budget, to learn initUnk.
  const PROBE = 5_000_000;
  let usedProbe = 0;
  for (const it of items) {
    const s = new Solver(it.puzzle, PROBE);
    const unk = s.phase1();
    it.solver = s;
    it.initUnk = unk < 0 ? s.N : unk;
    it.phase1Contradiction = unk < 0;
    usedProbe += s.workUsed;
  }

  // Split the remaining budget: 70% reserved for the four largest puzzles.
  // Shares are computed at solve time from the pool that is actually left
  // (actual work used is subtracted after each puzzle), so budget unused by
  // an easy puzzle rolls forward to the harder ones. A puzzle's share is
  // proportional to its remaining unknowns after phase 1.
  let remaining = Math.max(0, TOTAL_WORK - usedProbe);
  let bigPool = Math.min(remaining, Math.floor(TOTAL_WORK * 0.70));
  let smallPool = remaining - bigPool;
  const smallGroup = items.filter((it) => !bigSet.has(it.id));
  const bigGroup = items.filter((it) => bigSet.has(it.id));
  const solveGroup = (group, pool) => {
    const open = group
      .filter((it) => it.initUnk > 0 && !it.phase1Contradiction)
      .sort((a, b) => a.initUnk - b.initUnk || (a.id < b.id ? -1 : 1));
    let poolRem = pool;
    let wRem = 0;
    for (const it of open) wRem += it.initUnk;
    for (let i = 0; i < open.length; i++) {
      const it = open[i];
      const share = i === open.length - 1
        ? poolRem
        : Math.max(1_000_000, Math.floor((poolRem * it.initUnk) / wRem));
      it.share = Math.min(poolRem, share);
      const s = it.solver;
      s.workBudget = s.workUsed + it.share;
      s.budgetHit = false;
      const before = s.workUsed;
      const res = s.solve();
      poolRem = Math.max(0, poolRem - (s.workUsed - before));
      wRem -= it.initUnk;
      const grid = res.solved && verifyGrid(it.puzzle.W, it.puzzle.H, it.puzzle.rowClues, it.puzzle.colClues, res.grid)
        ? res.grid
        : s.best;
      mkdirSync(join(outputDir, it.id), { recursive: true });
      writeFileSync(join(outputDir, it.id, "solution.txt"), formatGrid(it.puzzle.W, it.puzzle.H, grid), "utf8");
    }
    return poolRem;
  };
  smallPool = solveGroup(smallGroup, smallPool);
  bigPool = solveGroup(bigGroup, bigPool + smallPool);

  for (const it of items) {
    if (it.initUnk > 0 && !it.phase1Contradiction) continue; // already solved above
    const grid = it.initUnk === 0 ? it.solver.phase1Grid : it.solver.best;
    mkdirSync(join(outputDir, it.id), { recursive: true });
    writeFileSync(join(outputDir, it.id, "solution.txt"), formatGrid(it.puzzle.W, it.puzzle.H, grid), "utf8");
  }
}

main();
