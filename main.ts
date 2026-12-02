// Nonogram solver: every puzzle is encoded as SAT (order-encoded block starts per line) and solved by a small
// CDCL solver (2-watched literals with blocker literals, VSIDS, 1UIP learning, Luby restarts, periodic learnt-clause
// reduction). Fully deterministic: the only budget is a conflict count (one global pool split over the remaining
// puzzles, smallest first); the clock is never read. If a puzzle exhausts its budget, the best partial grid is written.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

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
  ncell = 0; // vars 1..ncell are the cell vars: the only decision vars (aux vars are functionally determined)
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

  // returns -1 if no conflict; else conflict descriptor: clause offset (>=0) or encoded binary: -2 - (idx) using confl lits stored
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

  // 1 sat, 0 unsat, -1 budget exhausted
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
  s.ncell = W * H;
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
// small puzzles first; conflict budget scales with size
items.sort((a, b) => a.W * a.H - b.W * b.H || (a.id < b.id ? -1 : 1));
// one global conflict pool, split evenly over the puzzles still to do (unused budget rolls over to later, larger ones)
let pool = 45000;
for (let n = 0; n < items.length; n++) {
  const { id, W, H, rows, cols } = items[n]!;
  const s = encode(W, H, rows, cols);
  s.init();
  s.solve(Math.floor(pool / (items.length - n)));
  pool -= s.conflicts;
  const out: string[] = [];
  for (let y = 0; y < H; y++) {
    let q = '';
    for (let x = 0; x < W; x++) q += (s.assign[1 + y * W + x] === 1 || (s.assign[1 + y * W + x] === 0 && s.phase[1 + y * W + x] === 1)) ? '#' : '.';
    out.push(q);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
