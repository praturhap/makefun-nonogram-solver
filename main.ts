// Nonogram solver. Main engine: belief-propagation-guided decimation. Every row/column is a "line factor" whose
// exact cell marginals come from a forward/backward DP over block placements; rows and columns exchange damped
// messages, the most biased cells are fixed, and an exact line solver propagates the consequences. If that dead-ends,
// a CDCL SAT solver (order-encoded block starts, 2-watched literals, VSIDS, 1UIP, Luby restarts) finishes the job,
// seeded with the BP beliefs as phases and with a decreasing prefix of the decimation decisions as hard units.
// Fully deterministic: budgets are round / conflict counts, the clock is never read, and the only environment
// variables read are the MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR paths.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---- exact line solver: forward/backward DP. known: 0 unknown, 1 filled, 2 empty. ----
let dpF = new Uint8Array(1), dpB = new Uint8Array(1);
// Writes forced values (0 none, 1 filled, 2 empty) of the line into out[0..n); false on contradiction.
function lineForced(clue: number[], known: Int8Array, n: number, out: Int8Array): boolean {
  const k = clue.length;
  out.fill(0, 0, n);
  if (k === 0) {
    for (let i = 0; i < n; i++) { if (known[i] === 1) return false; out[i] = 2; }
    return true;
  }
  const S = n + 1, need = (k + 1) * S;
  if (dpF.length < need) { dpF = new Uint8Array(need * 2); dpB = new Uint8Array(need * 2); }
  const F = dpF, B = dpB;
  F.fill(0, 0, need); B.fill(0, 0, need);
  // F[j*S+i]: first j blocks fit in cells [0,i) and every known-filled cell there is covered
  F[0] = 1;
  for (let i = 1; i <= n; i++) F[i] = (F[i - 1] && known[i - 1] !== 1) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!, row = j * S, prow = row - S;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (F[row + i - 1] && known[i - 1] !== 1) v = 1;
      if (!v && i >= len) {
        const s = i - len;
        let ok = 1;
        for (let t = s; t < i; t++) if (known[t] === 2) { ok = 0; break; }
        if (ok) {
          if (s === 0) v = j === 1 ? 1 : 0;
          else if (known[s - 1] !== 1 && F[prow + s - 1]) v = 1;
        }
      }
      F[row + i] = v;
    }
  }
  if (!F[k * S + n]) return false;
  // B[j*S+i]: blocks j..k-1 fit in cells [i,n) and every known-filled cell there is covered
  B[k * S + n] = 1;
  for (let i = n - 1; i >= 0; i--) B[k * S + i] = (B[k * S + i + 1] && known[i] !== 1) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!, row = j * S, nrow = row + S;
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (B[row + i + 1] && known[i] !== 1) v = 1;
      if (!v && i + len <= n) {
        let ok = 1;
        for (let t = i; t < i + len; t++) if (known[t] === 2) { ok = 0; break; }
        if (ok) {
          if (i + len === n) v = j === k - 1 ? 1 : 0;
          else if (known[i + len] !== 1 && B[nrow + i + len + 1]) v = 1;
        }
      }
      B[row + i] = v;
    }
  }
  for (let i = 0; i < n; i++) {
    let canE = 0, canF = 0;
    if (known[i] !== 1) for (let j = 0; j <= k; j++) if (F[j * S + i] && B[j * S + i + 1]) { canE = 1; break; }
    if (known[i] !== 2) {
      outer: for (let j = 0; j < k; j++) {
        const len = clue[j]!;
        for (let s = Math.max(0, i - len + 1); s <= i; s++) {
          if (s + len > n) continue;
          let ok = 1;
          for (let t = s; t < s + len; t++) if (known[t] === 2) { ok = 0; break; }
          if (!ok) continue;
          if (s > 0) { if (known[s - 1] === 1 || !F[j * S + s - 1]) continue; } else if (j !== 0) continue;
          const e = s + len;
          if (e < n) { if (known[e] === 1 || !B[(j + 1) * S + e + 1]) continue; } else if (j !== k - 1) continue;
          canF = 1; break outer;
        }
      }
    }
    if (!canE && !canF) return false;
    if (canF && !canE) out[i] = 1; else if (canE && !canF) out[i] = 2;
  }
  return true;
}

// ---- grid state with line propagation and an undo trail ----
class Grid {
  g: Int8Array;
  trail: number[] = [];
  kb: Int8Array; ob: Int8Array;
  seen: Int32Array; gen = 0;
  W: number; H: number; rows: number[][]; cols: number[][];
  constructor(W: number, H: number, rows: number[][], cols: number[][]) {
    this.W = W; this.H = H; this.rows = rows; this.cols = cols;
    this.g = new Int8Array(W * H);
    this.kb = new Int8Array(Math.max(W, H)); this.ob = new Int8Array(Math.max(W, H));
    this.seen = new Int32Array(W + H);
  }
  // lines 0..H-1 are rows, H..H+W-1 columns; false on contradiction
  propagate(start: number[]): boolean {
    const { W, H, g, kb, ob, seen } = this;
    const q = start.slice();
    const gen = ++this.gen;
    for (const l of q) seen[l] = gen;
    let head = 0;
    while (head < q.length) {
      const l = q[head++]!;
      seen[l] = 0;
      const isRow = l < H, n = isRow ? W : H;
      if (isRow) for (let x = 0; x < W; x++) kb[x] = g[l * W + x]!;
      else for (let y = 0; y < H; y++) kb[y] = g[y * W + l - H]!;
      if (!lineForced(isRow ? this.rows[l]! : this.cols[l - H]!, kb, n, ob)) return false;
      for (let i = 0; i < n; i++) {
        const f = ob[i]!;
        if (!f) continue;
        const c = isRow ? l * W + i : i * W + (l - H);
        if (g[c] === 0) {
          g[c] = f; this.trail.push(c);
          const o = isRow ? H + i : i;
          if (seen[o] !== gen) { seen[o] = gen; q.push(o); }
        } else if (g[c] !== f) return false;
      }
    }
    return true;
  }
  set(c: number, v: number): boolean {
    this.g[c] = v; this.trail.push(c);
    return this.propagate([(c / this.W) | 0, this.H + (c % this.W)]);
  }
  undo(mark: number): void { while (this.trail.length > mark) this.g[this.trail.pop()!] = 0; }
}

// ---- belief propagation over line factors ----
class Bp {
  mr: Float64Array; mc: Float64Array; // row->cell and column->cell messages: P(filled)
  G: Float64Array; Bk: Float64Array; pf: Float64Array; ee: Float64Array; df: Float64Array;
  qb: Float64Array; ob: Float64Array; S: number;
  W: number; H: number; rows: number[][]; cols: number[][];
  constructor(W: number, H: number, rows: number[][], cols: number[][]) {
    this.W = W; this.H = H; this.rows = rows; this.cols = cols;
    this.mr = new Float64Array(W * H).fill(0.5); this.mc = new Float64Array(W * H).fill(0.5);
    const m = Math.max(W, H); this.S = m + 3;
    let mk = 1; for (const c of rows) mk = Math.max(mk, c.length); for (const c of cols) mk = Math.max(mk, c.length);
    this.G = new Float64Array((mk + 2) * this.S); this.Bk = new Float64Array((mk + 2) * this.S);
    this.pf = new Float64Array(m + 2); this.ee = new Float64Array(m + 2); this.df = new Float64Array(m + 3);
    this.qb = new Float64Array(m); this.ob = new Float64Array(m);
  }
  // q: prior P(filled) per cell of the line (from the crossing lines); out: message to each cell excluding its own prior
  line(clue: number[], q: Float64Array, n: number, out: Float64Array): boolean {
    const k = clue.length, { G, Bk, pf, ee, df, S } = this;
    if (k === 0) { for (let i = 0; i < n; i++) out[i] = 0.001; return true; }
    const N = n + 1; // virtual empty cell at index n
    pf[0] = 1;
    for (let i = 0; i < n; i++) { pf[i + 1] = pf[i]! * q[i]!; ee[i] = 1 - q[i]!; }
    ee[n] = 1;
    for (let j = 0; j <= k; j++) for (let i = 0; i <= N; i++) { G[j * S + i] = 0; Bk[j * S + i] = 0; }
    G[0] = 1;
    for (let i = 0; i <= N; i++) {
      if (i > 0) for (let j = 0; j <= k; j++) G[j * S + i] = G[j * S + i]! + G[j * S + i - 1]! * ee[i - 1]!;
      if (i >= N) break;
      for (let j = 0; j < k; j++) {
        const g = G[j * S + i]!, len = clue[j]!;
        if (g === 0 || i + len > n) continue;
        const t = (j + 1) * S + i + len + 1;
        G[t] = G[t]! + g * (pf[i + len]! / pf[i]!) * ee[i + len]!;
      }
    }
    const Z = G[k * S + N]!;
    if (!(Z > 0)) return false;
    Bk[k * S + N] = 1;
    for (let i = N - 1; i >= 0; i--) Bk[k * S + i] = ee[i]! * Bk[k * S + i + 1]!;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j]!;
      for (let i = N - 1; i >= 0; i--) {
        let v = ee[i]! * Bk[j * S + i + 1]!;
        if (i + len <= n) v += (pf[i + len]! / pf[i]!) * ee[i + len]! * Bk[(j + 1) * S + i + len + 1]!;
        Bk[j * S + i] = v;
      }
    }
    for (let i = 0; i <= n; i++) df[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j]!;
      for (let s = 0; s + len <= n; s++) {
        const g = G[j * S + s]!;
        if (g === 0) continue;
        const m = g * (pf[s + len]! / pf[s]!) * ee[s + len]! * Bk[(j + 1) * S + s + len + 1]!;
        df[s] = df[s]! + m; df[s + len] = df[s + len]! - m;
      }
    }
    let acc = 0;
    for (let i = 0; i < n; i++) {
      acc += df[i]!;
      let p = acc / Z;
      if (p < 1e-9) p = 1e-9; else if (p > 1 - 1e-9) p = 1 - 1e-9;
      const a = p / q[i]!, b = (1 - p) / (1 - q[i]!);
      out[i] = a / (a + b);
    }
    return true;
  }
  // one damped sweep over all rows then all columns; known cells are clamped
  sweep(g: Int8Array, damp: number): void {
    const { W, H, rows, cols, mr, mc, qb, ob } = this;
    const cl = (p: number) => (p < 0.001 ? 0.001 : p > 0.999 ? 0.999 : p);
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) { const c = y * W + x; qb[x] = g[c] === 1 ? 0.999 : g[c] === 2 ? 0.001 : cl(mc[c]!); }
      if (!this.line(rows[y]!, qb, W, ob)) return;
      for (let x = 0; x < W; x++) { const c = y * W + x; mr[c] = damp * mr[c]! + (1 - damp) * ob[x]!; }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) { const c = y * W + x; qb[y] = g[c] === 1 ? 0.999 : g[c] === 2 ? 0.001 : cl(mr[c]!); }
      if (!this.line(cols[x]!, qb, H, ob)) return;
      for (let y = 0; y < H; y++) { const c = y * W + x; mc[c] = damp * mc[c]! + (1 - damp) * ob[y]!; }
    }
  }
  belief(c: number): number { const a = this.mr[c]! * this.mc[c]!, b = (1 - this.mr[c]!) * (1 - this.mc[c]!); return a / (a + b); }
}

// BP-guided decimation. Each round: a few BP sweeps, then fix the `frac` most biased unknown cells (to their likely value)
// and line-propagate. On a dead end, backtrack by flipping the first decision of the most recent rounds (at most maxBT times).
// Returns the grid state (complete iff solved) plus the BP beliefs.
function decimate(W: number, H: number, rows: number[][], cols: number[][], maxBT: number) {
  const p = new Grid(W, H, rows, cols), bp = new Bp(W, H, rows, cols);
  const all: number[] = []; for (let l = 0; l < H + W; l++) all.push(l);
  if (!p.propagate(all)) return { p, bp, solved: false };
  for (let it = 0; it < 30; it++) bp.sweep(p.g, 0.5);
  const stack: { mark: number; cell: number; val: number; flipped: boolean }[] = [];
  let bt = 0;
  for (;;) {
    const unk: number[] = [];
    for (let c = 0; c < W * H; c++) if (p.g[c] === 0) unk.push(c);
    if (!unk.length) return { p, bp, solved: true };
    for (let s = 0; s < 8; s++) bp.sweep(p.g, 0.5);
    const sc = unk.map((c) => { const b = bp.belief(c); return [Math.abs(b - 0.5), c, b > 0.5 ? 1 : 2] as [number, number, number]; });
    sc.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
    const take = Math.max(1, Math.floor(unk.length * 0.03));
    const mark = p.trail.length;
    stack.push({ mark, cell: sc[0]![1], val: sc[0]![2], flipped: false });
    let good = true;
    for (let i = 0; i < take && i < sc.length; i++) {
      const [, c, v] = sc[i]!;
      if (p.g[c]) continue;
      if (!p.set(c, v)) { good = false; break; }
    }
    if (good) continue;
    for (;;) {
      if (++bt > maxBT || !stack.length) { if (p.trail.length > mark) p.undo(mark); return { p, bp, solved: false }; }
      const e = stack.pop()!;
      p.undo(e.mark);
      if (e.flipped) continue;
      if (p.set(e.cell, 3 - e.val)) { stack.push({ mark: e.mark, cell: e.cell, val: 3 - e.val, flipped: true }); break; }
      p.undo(e.mark);
    }
  }
}

// Compact CDCL SAT solver (2-watched literals, binary implication lists, 1UIP, VSIDS heap, phase saving, Luby restarts).
class Sat {
  nv = 0;
  assign: Int8Array = new Int8Array(0); // per var: 0 unassigned, 1 true, -1 false  (indexed by var)
  level: Int32Array = new Int32Array(0);
  reason: Int32Array = new Int32Array(0); // -1 none, -2 binary (rbin), >=0 clause offset
  rbin: Int32Array = new Int32Array(0);
  phase: Int8Array = new Int8Array(0);
  act: Float64Array = new Float64Array(0);
  heap: Int32Array = new Int32Array(0);
  hpos: Int32Array = new Int32Array(0);
  hn = 0;
  trail: Int32Array = new Int32Array(0);
  tn = 0;
  qh = 0;
  lims: number[] = [];
  bin: number[][] = [];
  pool: Int32Array = new Int32Array(1 << 20);
  pn = 0;
  inc = 1;
  conflicts = 0;
  seen: Uint8Array = new Uint8Array(0);
  pending: number[][] = [];
  ok = true;
  lrn: number[] = []; // offsets of learnt clauses of length > 2, for reduceDB
  cact: Float64Array = new Float64Array(0); // learnt-clause activity, indexed by pool offset

  newVar(): number { return this.nv++; }

  addClause(lits: number[]): void { this.pending.push(lits); }

  lval(l: number): number { const a = this.assign[l >> 1]!; return (l & 1) ? -a : a; }

  init(): void {
    const nv = this.nv;
    this.assign = new Int8Array(nv); this.level = new Int32Array(nv); this.reason = new Int32Array(nv).fill(-1);
    this.rbin = new Int32Array(nv); this.phase = new Int8Array(nv).fill(-1); this.act = new Float64Array(nv);
    this.heap = new Int32Array(nv); this.hpos = new Int32Array(nv).fill(-1); this.trail = new Int32Array(nv + 1);
    this.seen = new Uint8Array(nv);
    this.cact = new Float64Array(this.pool.length);
    this.wn = new Int32Array(2 * nv);
    for (let i = 0; i < 2 * nv; i++) { this.bin.push([]); this.wl.push(new Int32Array(0)); }
    // decisions on all vars: VSIDS activity guides the choice (restricting to cell vars
    // was measured worse on i007: 145k vs 114k conflicts)
    for (let v = 0; v < nv; v++) this.hinsert(v);
    for (const c of this.pending) {
      if (!this.ok) break;
      // the encoding never emits duplicate literals, so no dedupe pass is needed
      const ls = c;
      if (ls.length === 0) { this.ok = false; break; }
      if (ls.length === 1) { if (this.lval(ls[0]!) === -1) this.ok = false; else if (this.lval(ls[0]!) === 0) this.enq(ls[0]!, -1, 0); continue; }
      if (ls.length === 2) { this.bin[ls[0]! ^ 1]!.push(ls[1]!); this.bin[ls[1]! ^ 1]!.push(ls[0]!); continue; }
      this.attach(ls);
    }
    this.pending = [];
    if (this.ok && this.propagate() !== -1) this.ok = false;
  }

  attach(ls: number[], learnt = false): number {
    const n = ls.length;
    if (this.pn + n + 1 > this.pool.length) {
      const np = new Int32Array(this.pool.length * 2); np.set(this.pool); this.pool = np;
      const nc = new Float64Array(this.pool.length); nc.set(this.cact); this.cact = nc;
    }
    const off = this.pn;
    this.pool[off] = n;
    for (let i = 0; i < n; i++) this.pool[off + 1 + i] = ls[i]!;
    this.pn += n + 1;
    this.wpush(ls[0]!, off, ls[1]!);
    this.wpush(ls[1]!, off, ls[0]!);
    if (learnt) this.lrn.push(off);
    return off;
  }

  enq(l: number, r: number, rb: number): void {
    const v = l >> 1;
    this.assign[v] = (l & 1) ? -1 : 1;
    this.level[v] = this.lims.length;
    this.reason[v] = r;
    this.rbin[v] = rb;
    this.trail[this.tn++] = l;
  }

  // propagate() returns -1 if no conflict, -2 for a binary conflict (literals in c0/c1), else the conflicting clause offset
  c0 = 0; c1 = 0;
  // watch lists: per literal a typed array of (clause offset, blocker literal) pairs, wn = used length in ints
  wl: Int32Array[] = [];
  wn: Int32Array = new Int32Array(0);
  wpush(l: number, off: number, blk: number): void {
    let a = this.wl[l]!;
    const n = this.wn[l]!;
    if (n + 2 > a.length) { const b = new Int32Array(Math.max(8, a.length * 2)); b.set(a); this.wl[l] = a = b; }
    a[n] = off; a[n + 1] = blk; this.wn[l] = n + 2;
  }
  propagate(): number {
    const { wl, wn, bin, pool, assign, trail, level, reason, rbin } = this;
    const lvl = this.lims.length;
    let tn = this.tn;
    let qh = this.qh;
    while (qh < tn) {
      const p = trail[qh++]!; // p true
      const bl = bin[p]!;
      for (let i = 0; i < bl.length; i++) {
        const q = bl[i]!;
        const a = assign[q >> 1]!;
        const vq = (q & 1) ? -a : a;
        if (vq === 1) continue;
        if (vq === -1) { this.c0 = p ^ 1; this.c1 = q; this.tn = tn; this.qh = qh; return -2; }
        const v = q >> 1;
        assign[v] = (q & 1) ? -1 : 1; level[v] = lvl; reason[v] = -2; rbin[v] = p ^ 1; trail[tn++] = q;
      }
      const fl = p ^ 1; // literal that became false
      const ws = wl[fl]!;
      const n = wn[fl]!;
      let j = 0, i = 0;
      while (i < n) {
        const off = ws[i]!, blk = ws[i + 1]!;
        i += 2;
        const ab = assign[blk >> 1]!;
        if (((blk & 1) ? -ab : ab) === 1) { ws[j] = off; ws[j + 1] = blk; j += 2; continue; }
        const len = pool[off]!;
        if (len < 0) continue; // deleted by reduceDB: drop from this watch list
        let l0 = pool[off + 1]!;
        if (l0 === fl) { l0 = pool[off + 2]!; pool[off + 1] = l0; pool[off + 2] = fl; }
        // now pool[off+2] == fl ; pool[off+1] = other watch
        const a0 = assign[l0 >> 1]!;
        const v0 = (l0 & 1) ? -a0 : a0;
        if (v0 === 1) { ws[j] = off; ws[j + 1] = l0; j += 2; continue; }
        let found = false;
        for (let k = 3; k <= len; k++) {
          const lk = pool[off + k]!;
          const ak = assign[lk >> 1]!;
          if (((lk & 1) ? -ak : ak) !== -1) {
            pool[off + 2] = lk; pool[off + k] = fl;
            this.wpush(lk, off, l0);
            found = true;
            break;
          }
        }
        if (found) continue;
        ws[j] = off; ws[j + 1] = l0; j += 2;
        if (v0 === -1) {
          while (i < n) ws[j++] = ws[i++]!;
          wn[fl] = j;
          this.tn = tn; this.qh = qh;
          return off;
        }
        const v = l0 >> 1;
        assign[v] = (l0 & 1) ? -1 : 1; level[v] = lvl; reason[v] = off; trail[tn++] = l0;
      }
      wn[fl] = j;
    }
    this.tn = tn; this.qh = qh;
    return -1;
  }

  // heap (max-activity)
  hless(a: number, b: number): boolean { return this.act[a]! > this.act[b]! || (this.act[a]! === this.act[b]! && a < b); }
  hup(i: number): void {
    const h = this.heap, x = h[i]!;
    while (i > 0) { const p = (i - 1) >> 1; if (!this.hless(x, h[p]!)) break; h[i] = h[p]!; this.hpos[h[i]!] = i; i = p; }
    h[i] = x; this.hpos[x] = i;
  }
  hdown(i: number): void {
    const h = this.heap, x = h[i]!;
    for (;;) {
      let c = 2 * i + 1; if (c >= this.hn) break;
      if (c + 1 < this.hn && this.hless(h[c + 1]!, h[c]!)) c++;
      if (!this.hless(h[c]!, x)) break;
      h[i] = h[c]!; this.hpos[h[i]!] = i; i = c;
    }
    h[i] = x; this.hpos[x] = i;
  }
  hinsert(v: number): void { if (this.hpos[v]! >= 0) return; this.heap[this.hn] = v; this.hpos[v] = this.hn; this.hn++; this.hup(this.hn - 1); }
  hpop(): number {
    const v = this.heap[0]!; this.hn--; this.hpos[v] = -1;
    if (this.hn > 0) { this.heap[0] = this.heap[this.hn]!; this.hpos[this.heap[0]!] = 0; this.hdown(0); }
    return v;
  }
  bump(v: number): void {
    this.act[v] = this.act[v]! + this.inc;
    if (this.act[v]! > 1e100) { for (let i = 0; i < this.nv; i++) this.act[i] = this.act[i]! * 1e-100; this.inc *= 1e-100; }
    if (this.hpos[v]! >= 0) this.hup(this.hpos[v]!);
  }

  cancel(lvl: number): void {
    const to = this.lims[lvl]!;
    for (let i = this.tn - 1; i >= to; i--) {
      const l = this.trail[i]!, v = l >> 1;
      this.phase[v] = (l & 1) ? -1 : 1;
      this.assign[v] = 0;
      this.hinsert(v);
    }
    this.tn = to; this.qh = to; this.lims.length = lvl;
  }

  // analyze conflict -> learned clause (first lit = asserting), returns backjump level
  learnt: number[] = [];
  touched: number[] = [];
  pathC = 0;
  visit(q: number): void {
    const v = q >> 1;
    if (!this.seen[v] && this.level[v]! > 0) {
      this.seen[v] = 1; this.touched.push(v); this.bump(v);
      if (this.level[v]! >= this.lims.length) this.pathC++; else this.learnt.push(q);
    }
  }
  analyze(confl: number): number {
    const { seen, level, pool } = this;
    const learnt = this.learnt; learnt.length = 1;
    let p = -1, idx = this.tn - 1;
    this.touched.length = 0;
    this.pathC = 0;
    if (confl >= 0) this.cact[confl] = this.cact[confl]! + 1;
    if (confl === -2) { this.visit(this.c0); this.visit(this.c1); }
    else { const len = pool[confl]!; for (let k = 1; k <= len; k++) this.visit(pool[confl + k]!); }
    for (;;) {
      while (!seen[this.trail[idx]! >> 1]) idx--;
      p = this.trail[idx]!; idx--;
      const v = p >> 1;
      seen[v] = 0; this.pathC--;
      if (this.pathC === 0) break;
      const r = this.reason[v]!;
      if (r === -2) this.visit(this.rbin[v]!);
      else {
        this.cact[r] = this.cact[r]! + 1;
        const len = pool[r]!; for (let k = 1; k <= len; k++) { const q = pool[r + k]!; if ((q >> 1) !== v) this.visit(q); }
      }
    }
    learnt[0] = p ^ 1;
    for (const v of this.touched) seen[v] = 0;
    let bj = 0;
    if (learnt.length > 1) {
      let mi = 1;
      for (let i = 2; i < learnt.length; i++) if (level[learnt[i]! >> 1]! > level[learnt[mi]! >> 1]!) mi = i;
      const t = learnt[mi]!; learnt[mi] = learnt[1]!; learnt[1] = t;
      bj = level[t >> 1]!;
    }
    this.inc /= 0.95;
    return bj;
  }

  // Periodically drop half of the learnt clauses (lowest activity, not locked as a reason),
  // so propagation stays fast on long runs. Learnt clauses are redundant, so deleting is sound.
  // Clauses learnt since the last reduction get a grace period (they start at activity 0).
  assum: number[] = []; na = 0;
  lrnMark = 0;
  reduceDB(): void {
    const locked = new Set<number>();
    for (let v = 0; v < this.nv; v++) {
      if (this.assign[v] !== 0 && this.reason[v]! >= 0) locked.add(this.reason[v]!);
    }
    const old = this.lrn.slice(0, this.lrnMark);
    const recent = this.lrn.slice(this.lrnMark);
    const survivors: number[] = [];
    for (const off of old) {
      if (this.pool[off]! < 0) continue;
      this.cact[off] = this.cact[off]! * 0.5; // decay
      survivors.push(off);
    }
    // delete the lower-activity half of the old, unlocked clauses
    const ranked = survivors.filter((off) => !locked.has(off)).sort((a, b) => this.cact[a]! - this.cact[b]!);
    const ndel = ranked.length >> 1;
    const del = new Set<number>(ranked.slice(0, ndel));
    for (const off of del) this.pool[off] = -1;
    // purge deleted clauses from all watch lists
    for (let l = 0; l < 2 * this.nv; l++) {
      const ws = this.wl[l]!, n = this.wn[l]!;
      let j = 0;
      for (let i = 0; i < n; i += 2) if (this.pool[ws[i]!]! >= 0) { ws[j] = ws[i]!; ws[j + 1] = ws[i + 1]!; j += 2; }
      this.wn[l] = j;
    }
    this.lrn = survivors.filter((off) => !del.has(off)).concat(recent);
    this.lrnMark = this.lrn.length;
  }

  static luby(i: number): number {
    let k = 1;
    while ((1 << k) - 1 < i + 1) k++;
    while (true) {
      if ((1 << k) - 1 === i + 1) return 1 << (k - 1);
      i = i - (1 << (k - 1)) + 1;
      k = 1; while ((1 << k) - 1 < i + 1) k++;
    }
  }

  // 1 sat, 0 unsat, -1 budget exhausted, -3 assumed prefix inconsistent
  solve(maxConflicts: number): number {
    if (!this.ok) return 0;
    let restarts = 0, nextRestart = 100 * Sat.luby(0);
    let sinceRestart = 0;
    for (;;) {
      const confl = this.propagate();
      if (confl !== -1) {
        this.conflicts++; sinceRestart++;
        if (this.lims.length === 0) return 0;
        if (this.conflicts > maxConflicts) return -1;
        if (this.conflicts % 20000 === 0) this.reduceDB();
        const bj = this.analyze(confl);
        this.cancel(bj);
        const L = this.learnt;
        if (L.length === 1) this.enq(L[0]!, -1, 0);
        else if (L.length === 2) { this.bin[L[0]! ^ 1]!.push(L[1]!); this.bin[L[1]! ^ 1]!.push(L[0]!); this.enq(L[0]!, -2, L[1]!); }
        else { const off = this.attach(L, true); this.enq(L[0]!, off, 0); }
      } else {
        if (sinceRestart >= nextRestart) { restarts++; sinceRestart = 0; nextRestart = 100 * Sat.luby(restarts); if (this.lims.length > 0) this.cancel(0); }
        // assumptions: the first `na` literals of `assum` are decided in order, one level each (a literal that is
        // already true gets an empty level); a false one means the assumed prefix is inconsistent: return -3
        if (this.lims.length < this.na) {
          const a = this.assum[this.lims.length]!;
          const av = this.lval(a);
          if (av === -1) return -3;
          this.lims.push(this.tn);
          if (av === 0) this.enq(a, -1, 0);
          continue;
        }
        let v = -1;
        while (this.hn > 0) { const c = this.hpop(); if (this.assign[c] === 0) { v = c; break; } }
        if (v < 0) return 1;
        this.lims.push(this.tn);
        this.enq(this.phase[v] === 1 ? v * 2 : v * 2 + 1, -1, 0);
      }
    }
  }
}

function encode(W: number, H: number, rows: number[][], cols: number[][]): Sat {
  const s = new Sat();
  const T = s.newVar(); // var 0 const true
  for (let c = 0; c < W * H; c++) s.newVar(); // cell vars 1..N
  s.addClause([2 * T]);
  const TRUE = 2 * T, FALSE = 2 * T + 1;
  const add = (ls: number[]) => { if (ls.includes(TRUE)) return; const f = ls.filter((x) => x !== FALSE); s.addClause(f); };
  const neg = (l: number) => l ^ 1;
  const line = (cl: number[], n: number, cellLit: (i: number) => number) => {
    const k = cl.length;
    if (k === 0) { for (let i = 0; i < n; i++) add([neg(cellLit(i))]); return; }
    let sum = 0; for (const b of cl) sum += b;
    const slack = n - (sum + k - 1);
    const a: number[] = []; let acc = 0;
    for (let j = 0; j < k; j++) { a.push(acc); acc += cl[j]! + 1; }
    const Y: number[][] = [];
    for (let j = 0; j < k; j++) { const r: number[] = []; for (let d = 1; d <= slack; d++) r[d] = 2 * s.newVar(); Y.push(r); }
    const y = (j: number, d: number) => (d <= 0 ? TRUE : d > slack ? FALSE : Y[j]![d]!);
    for (let j = 0; j < k; j++) for (let d = 1; d <= slack; d++) {
      if (d < slack) add([neg(y(j, d + 1)), y(j, d)]);
      if (j + 1 < k) add([neg(y(j, d)), y(j + 1, d)]);
    }
    const cover: number[][] = Array.from({ length: n }, () => []);
    for (let j = 0; j < k; j++) {
      const b = cl[j]!;
      for (let i = a[j]!; i < a[j]! + slack + b; i++) {
        const lo = i - b + 1 - a[j]!, hi = i - a[j]!;
        // block j covers cell i iff d in [lo, hi]
        const A = y(j, lo), Bn = neg(y(j, hi + 1));
        const cv = 2 * s.newVar();
        add([neg(cv), A]); add([neg(cv), Bn]); add([neg(A), neg(Bn), cv]);
        add([neg(cv), cellLit(i)]);
        cover[i]!.push(cv);
      }
    }
    for (let i = 0; i < n; i++) add([neg(cellLit(i)), ...cover[i]!]);
  };
  for (let r = 0; r < H; r++) line(rows[r]!, W, (i) => 2 * (1 + r * W + i));
  for (let c = 0; c < W; c++) line(cols[c]!, H, (i) => 2 * (1 + i * W + c));
  return s;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const cl = (s: string | undefined) => { const a = (s ?? '0').trim().split(/\s+/).map(Number); return a.length === 1 && a[0] === 0 ? [] : a; };
const items = readdirSync(I).sort().map((id) => {
  const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').split('\n');
  const [W, H] = lines[0]!.trim().split(/\s+/).map(Number) as [number, number];
  const rows: number[][] = [], cols: number[][] = [];
  for (let i = 0; i < H; i++) rows.push(cl(lines[1 + i]));
  for (let i = 0; i < W; i++) cols.push(cl(lines[1 + H + i]));
  return { id, W, H, rows, cols };
});
// small puzzles first
items.sort((a, b) => a.W * a.H - b.W * b.H || (a.id < b.id ? -1 : 1));
// SAT fallback: one global conflict pool, split over the puzzles still to do (unused budget rolls over)
let pool = 40000;
const KEEPS = [0.85, 0.7, 0.5, 0.25, 0];
for (let n = 0; n < items.length; n++) {
  const { id, W, H, rows, cols } = items[n]!;
  const N = W * H;
  const { p, bp, solved } = decimate(W, H, rows, cols, 4);
  const cell = new Uint8Array(N); // 1 filled
  if (solved) {
    for (let c = 0; c < N; c++) cell[c] = p.g[c] === 1 ? 1 : 0;
  } else {
    // decimation dead-ended: SAT seeded with BP beliefs as phases and a prefix of the decisions as units
    // (a prefix that turns out wrong is refuted quickly; then a shorter prefix is tried)
    const budget = Math.floor(pool / (items.length - n));
    const T = p.trail.length;
    for (let c = 0; c < N; c++) cell[c] = p.g[c] === 1 || (p.g[c] === 0 && bp.belief(c) > 0.5) ? 1 : 0;
    const s = encode(W, H, rows, cols);
    s.init();
    for (let c = 0; c < N; c++) s.phase[1 + c] = cell[c] ? 1 : -1;
    for (let i = 0; i < T; i++) { const c = p.trail[i]!; s.assum.push(2 * (1 + c) + (p.g[c] === 1 ? 0 : 1)); }
    let res = -1;
    for (let r = 0; r < KEEPS.length && res !== 1 && res !== 0; r++) {
      s.na = Math.floor(KEEPS[r]! * T);
      if (s.lims.length > s.na) s.cancel(s.na);
      res = s.solve(s.conflicts + Math.floor((budget - s.conflicts) / (KEEPS.length - r)));
    }
    pool -= s.conflicts;
    for (let c = 0; c < N; c++) cell[c] = s.assign[1 + c] === 1 || (s.assign[1 + c] === 0 && s.phase[1 + c] === 1) ? 1 : 0;
  }
  const out: string[] = [];
  for (let y = 0; y < H; y++) {
    let q = '';
    for (let x = 0; x < W; x++) q += cell[y * W + x] ? '#' : '.';
    out.push(q);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
