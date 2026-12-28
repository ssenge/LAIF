# Search for the case tree of FULL_RULE.md, Section 5. A cut is decided only as far as needed: a question 'M' (pair j, integer weights om) splits by the sides of the proxies with positive weight,
# a question 'A' (earlier question number f, candidate z) puts z into U or into R of the cut of question f.
# usage: lazytree.py q P Q outfile limit [FROM=file part parts] [KA=n] [KM=n]
# At the time limit the open nodes go to outfile.todo; a later run continues them with FROM (lines n with n % parts = part).
import sys, time, json, gzip
import numpy as np, highspy
from mixture import tables, value
a_ = [z for z in sys.argv[1:] if '=' not in z]; op = dict(z.split('=') for z in sys.argv[1:] if '=' in z)
q, P, Q = map(int, a_[:3]); out = a_[3]; LIM = float(a_[4]); part, parts = map(int, a_[5:7]) if len(a_) > 6 else (0, 1); KA, KM = int(op.get('KA', 4)), int(op.get('KM', 2))
lam = P/Q; W = 840; inf = highspy.kHighsInf; T0 = time.time(); DEL = -1; sys.setrecursionlimit(100000)
def lin(ts):                               # terms (c, a, b) = c*D(a,b), (c, key) = c*aux variable, (c,) = constant
    r = {}; c = 0
    for t in ts:
        if len(t) == 1: c += t[0]
        elif len(t) == 2: r[t[1]] = r.get(t[1], 0)+t[0]
        else:
            x, a, b = t
            if a < b: r[a, b] = r.get((a, b), 0)+x
            else: r[b, a] = r.get((b, a), 0)-x; c += x
    return {k: v for k, v in r.items() if v}, c
def urow(f, j, u): return (('u', f, u), 0)+lin([(1, j, u), (-1, ('m', f))])
def rrow(f, k, z, y): return (('r', f, k, z, y), 0)+lin([(1, ('r', f, k)), (-1, z, y)])
class Fact:                                # one cut: pair (i,j), weights om on proxies, known members of U and R
    def __init__(s, f, j, om, side): s.f, s.j, s.i, s.om, s.U, s.R = f, j, (j-1) % q, om, [(j-1) % q]+[k for k in side if side[k]], [j]+[k for k in side if not side[k]]
    def rows(s):
        o = [urow(s.f, s.j, u) for u in s.U]; main = [(Q*W, ('m', s.f))]
        for k, w in s.om.items():
            if k in s.U: main.append((-P*w, ('r', s.f, k))); o += [rrow(s.f, k, z, y) for y in s.R for z in {k, s.i}]
            else: main.append((-P*w, s.i, k))
        return o+[(('b', s.f), 1)+lin(main)]
    def put(s, z, inU):
        t = Fact.__new__(Fact); t.f, t.j, t.i, t.om = s.f, s.j, s.i, s.om; t.U = s.U+[z] if inU else s.U; t.R = s.R if inU else s.R+[z]
        return t, [urow(s.f, s.j, z)] if inU else [rrow(s.f, k, a, z) for k in s.om if k in s.U for a in {k, s.i}]
ROOT = [(('T', a, b, c), 0)+lin([(1, a, b), (1, b, c), (-1, a, c)]) for a in range(q) for b in range(q) for c in range(q) if len({a, b, c}) == 3]
sn = {}
for r in ROOT: sn.setdefault((tuple(sorted(r[2].items())), r[3]), r)
ROOT = list(sn.values())+[(('Y', j), 0)+lin([(1, j-1, j), (-1, q-1, 0)]) for j in range(1, q)]
EI = np.array([], dtype=np.int32); EV = np.array([])
class LP:
    def __init__(s):
        s.h = highspy.Highs()
        for o, v in (('output_flag', False), ('threads', 1), ('presolve', 'off'), ('solver', 'simplex')): s.h.setOptionValue(o, v)
        s.col = {}; s.h.addCol(-1., -10., 1., 0, EI, EV); s.col[DEL] = 0; s.rows = []; s.n = 0
        for a in range(q):
            for b in range(a+1, q): s.var((a, b))
        s.add(ROOT)
    def var(s, k): s.col[k] = len(s.col); s.h.addCol(0., 0., 1., 0, EI, EV)
    def add(s, rows):
        for tag, st, r, c in rows:
            for k in r:
                if k not in s.col: s.var(k)
            m = max(map(abs, r.values())); ix = [s.col[k] for k in r]; vl = [r[k]/m for k in r]
            if st: ix.append(0); vl.append(-1.)
            s.h.addRow(-c/m, inf, len(ix), np.array(ix, dtype=np.int32), np.array(vl))
        s.rows += rows
    def cut(s, n):
        m = len(s.rows)
        if m > n: s.h.deleteRows(m-n, np.arange(n, m, dtype=np.int32)); del s.rows[n:]
    def solve(s):
        s.n += 1; s.h.run()
        if s.h.getModelStatus() != highspy.HighsModelStatus.kOptimal: s.h.clearSolver(); s.h.run(); assert s.h.getModelStatus() == highspy.HighsModelStatus.kOptimal
        return -s.h.getInfo().objective_function_value
def check(cert):
    g = {}; c = 0; st = False
    for (tag, s, r, k), y in cert:
        if y: st |= bool(s); c += y*k
        for v, x in r.items(): g[v] = g.get(v, 0)+y*x
    t = c+sum(x for x in g.values() if x > 0); return t < 0 or t == 0 and st
def certificate(lp):
    du = lp.h.getSolution().row_dual; use = [(r, abs(y)/max(map(abs, r[2].values()))) for r, y in zip(lp.rows, du) if abs(y) > 1e-9]
    for B in (14, 24, 36):
        c = [(r, round(y*2**B)) for r, y in use]
        if check(c): return [[list(r[0]), y] for r, y in c if y]
    return None
cnt = dict(nodes=0, leaves=0, lps=0); fo = gzip.open(out, 'wt'); last = [T0]; prog = [0.]; rest = open(out+'.todo', 'w'); nrest = [0]
def emit(path, what): fo.write(json.dumps([path, what])+'\n')
def kids(facts, d):                        # d = ['M', j, om list] or ['A', number of fact, z]: list of (answer, new facts, new rows)
    if d[0] == 'A':
        n = next(n for n, F in enumerate(facts) if F.f == d[1]); res = []
        for a in (1, 0): F, rows = facts[n].put(d[2], a); res.append((a, facts[:n]+[F]+facts[n+1:], rows))
        return res
    j = d[1]; om = {k: w for k, w in enumerate(d[2]) if w}; ks = [k for k in om if k != (j-1) % q]; f = max([F.f for F in facts], default=-1)+1; res = []
    for a in range(1 << len(ks)): F = Fact(f, j, om, {k: a >> b & 1 for b, k in enumerate(ks)}); res.append((a, facts+[F], F.rows()))
    return res
BL = float(op.get('BL', .5))
def weights(D, j):
    mu, r, ks = tables(D, (j-1) % q, j); t, w, _ = value(mu, r, lam); o = np.floor(w*W+.5).astype(int); o[np.argmax(o)] += W-o.sum(); om = [0]*q
    for k, y in zip(ks, o): om[k] = int(y)
    return mu, r, o, om
def questions(lp, facts, Da):
    x = lp.h.getSolution().col_value; D = np.zeros((q, q)); A = []; M = []
    for a in range(q):
        for b in range(a+1, q): v = x[lp.col[a, b]]; D[a, b] = v; D[b, a] = 1-v
    for F in facts:
        mu = x[lp.col['m', F.f]]; r = {k: x[lp.col['r', F.f, k]] for k in F.om if k in F.U}
        for z in range(q):
            if z in F.U or z in F.R: continue
            v = min(mu-D[F.j, z], max([max(D[k, z], D[F.i, z])-r[k] for k in r], default=-1))
            if v > 1e-7: A.append((v, ['A', F.f, z]))
    for j in range(q):
        mu, r, o, om = weights(D, j); t2 = float((mu-lam*(o@r)/W).max())
        if t2 < -1e-9:
            M.append((-t2, ['M', j, om]))
            if Da is not None:               # in-out separation: weights that are best at an average point and still exclude D
                o, om = weights((1-BL)*D+BL*Da, j)[2:]; t3 = float((mu-lam*(o@r)/W).max())
                if t3 < .3*t2: M.append((-t2, ['M', j, om]))
    asked = [(F.j, F.om) for F in facts]; M = [z for z in M if (z[1][1], {k: w for k, w in enumerate(z[1][2]) if w}) not in asked]      # repeating a question gives nothing: decide more sides (A) instead
    A.sort(key=lambda z: -z[0]); M.sort(key=lambda z: -z[0]); return [d for _, d in A[:KA]]+[d for _, d in M[:2*KM]], D
PW = float(op.get('PW', 3))
def go(lp, facts, path, depth, wt, v0=1., Da=None):
    cnt['nodes'] += 1; now = time.time()
    if now-T0 > LIM: rest.write(json.dumps(path)+'\n'); nrest[0] += 1; return
    if now-last[0] > 30: last[0] = now; print('%.0fs' % (now-T0), cnt, 'prog %.5f depth %d' % (prog[0], depth), flush=True)
    Q_, D = questions(lp, facts, Da); Da = D if Da is None else .8*Da+.2*D
    if not Q_: emit(path, ['open', D.tolist()]); print('OPEN: matrix without good candidate at this lam', D.round(4).tolist(), flush=True); raise StopIteration
    n = len(lp.rows); best = None
    for d in Q_:
        live = []; dead = []
        for a, fs, rows in kids(facts, d):
            lp.add(rows); v = lp.solve(); cnt['lps'] += 1; c = certificate(lp) if v < 1e-7 else None; lp.cut(n)
            if c is None: live.append((v, a, fs, rows))
            else: dead.append((a, c))
            if best and sum((max(z[0], 0)/v0)**PW for z in live) > best[0]: break
        else:
            sc = sum((max(z[0], 0)/v0)**PW for z in live)
            if best is None or sc < best[0]: best = (sc, d, live, dead)
            if sc <= 0: break
    _, d, live, dead = best
    for a, c in dead: cnt['leaves'] += 1; emit(path+[[d, a]], c)
    if not live: prog[0] += wt
    for v, a, fs, rows in sorted(live, key=lambda z: z[0]): lp.add(rows); lp.solve(); go(lp, fs, path+[[d, a]], depth+1, wt/len(live), max(v, 1e-9), Da); lp.cut(n)
if __name__ == '__main__':
    lp = LP(); st = 'closed'; n0 = len(lp.rows); starts = [json.loads(l) for n, l in enumerate(open(op['FROM'])) if n % parts == part] if 'FROM' in op else [[]]
    try:
        for path in starts:
            facts = []; lp.cut(n0)
            for d, a in path: facts, rows = next((fs, r) for b, fs, r in kids(facts, d) if b == a); lp.add(rows)
            go(lp, facts, path, len(path), 1/len(starts), max(lp.solve(), 1e-9))
    except StopIteration: st = 'OPEN'
    if nrest[0]: st = 'TIME LIMIT, open nodes %d' % nrest[0]
    fo.close(); rest.close(); print('q %d lam %d/%d part %d/%d' % (q, P, Q, part, parts), st, cnt, 'prog %.5f time %.0f' % (prog[0], time.time()-T0))
