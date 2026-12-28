"""Exact branch and bound for Lemma 4.   python3 -I verify.py --shard i --of N [--out DIR]
Exit code 0: every cell of the shard VERIFIED.  1: a violating point or an undecided box was found."""
import sys, os, json, hashlib, time, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from bound import bound
from cells import CELLS, shard_cells
from ref import refM
GRID = 2**30

def leaf_hash(leaves):
    return hashlib.sha256('\n'.join(sorted(json.dumps(x, separators=(',', ':')) for x in leaves)).encode()).hexdigest()

def label(b, neg):
    """Leaf label: 'I:tag', or a rational upper bound of M (rounded up to the grid 2^-30, never above -margin)."""
    if b[0] == 'I': return 'I:'+b[1]
    return str(min(F(-((-b[1]*GRID).__floor__()), GRID), neg))

def solve(k, neg, drop='', maxnodes=10**6, maxdepth=30):
    """Bisect cell k until every box is decided.  Returns (leaves, stats, failure or None)."""
    chart, part, L, H = CELLS[k]
    wid = [H[i]-L[i] for i in range(7)]
    minw = F(1, 2**maxdepth)
    ok = lambda b: b[0] == 'I' or b[1] <= neg
    leaves, ev, nodes, bad = [], 1, 0, None
    def leaf(lo, hi, b): leaves.append([k, [[str(p), str(q)] for p, q in zip(lo, hi)], label(b, neg)])
    b = bound(L, H, chart, part, neg, drop)
    if ok(b):
        leaf(L, H, b); return leaves, (ev, nodes), None
    stack = [(L, H, b[1])]
    full = [F(1), F(1), F(1), F(3) if chart == 0 else F(1, 3), F(1), F(1), F(2)]
    if chart == 1: full[0] = F(1, 2)
    while stack:
        lo, hi, u = stack.pop(); nodes += 1
        mid = tuple((p+q)/2 for p, q in zip(lo, hi))
        r = refM(mid, chart, part, drop)                                    # exact point value, used only to report violations
        if r is not None and r > neg:
            return leaves, (ev, nodes), dict(kind='VIOLATION', cell=k, point=[str(t) for t in mid], M=str(r), M_approx=float(r))
        best = None
        for i in range(7):                                                  # try all halvings, keep the best (heuristic, exact arithmetic)
            w = hi[i]-lo[i]
            if w <= 0 or w < minw*wid[i]: continue
            h1 = hi[:i]+(mid[i],)+hi[i+1:]; l2 = lo[:i]+(mid[i],)+lo[i+1:]
            p = bound(lo, h1, chart, part, neg, drop); q = bound(l2, hi, chart, part, neg, drop); ev += 2
            wr = w/full[i]
            sc = -(wr/50+(wr/10 if 5*wr > 1 else 0))
            for t in (p, q):
                if not ok(t): sc += F(1, 50)+min(t[1], 4)
            if best is None or sc < best[0]: best = (sc, h1, l2, p, q)
        if best is None or nodes > maxnodes:                                # record, go on looking for a violating point up to maxnodes
            bad = bad or dict(kind='UNDECIDED', cell=k, box=[[str(p), str(q)] for p, q in zip(lo, hi)], bound_approx=float(u))
            if nodes > maxnodes: break
            continue
        _, h1, l2, p, q = best
        for a, c, t in ((lo, h1, p), (l2, hi, q)):
            if ok(t): leaf(a, c, t)
        todo = [(a, c, t[1]) for a, c, t in ((lo, h1, p), (l2, hi, q)) if not ok(t)]
        stack += sorted(todo, key=lambda e: e[2])                           # worse child first: finds violations sooner
    return leaves, (ev, nodes), bad

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--shard', type=int, required=True); ap.add_argument('--of', type=int, required=True)
    ap.add_argument('--out', default='certs'); ap.add_argument('--margin', default='1/1000000')
    ap.add_argument('--drop', default='', choices=['', 'b', 'd'], help='negative tests only: ignore a constraint')
    ap.add_argument('--cells', default='', help='tests only: comma list of cell ids instead of the whole shard')
    ap.add_argument('--maxnodes', type=int, default=10**6)
    a = ap.parse_args(); assert 0 <= a.shard < a.of
    neg = -F(a.margin); cells = [int(t) for t in a.cells.split(',')] if a.cells else shard_cells(a.shard, a.of)
    print('shard %d of %d: %d cells of %d, claim M <= %s' % (a.shard, a.of, len(cells), len(CELLS), neg), flush=True)
    t0 = time.time(); leaves, fails, ev, nodes = [], [], 0, 0
    for k in cells:
        lv, st, bad = solve(k, neg, a.drop, a.maxnodes)
        leaves += lv; ev += st[0]; nodes += st[1]
        if bad: fails.append(bad); print('NOT VERIFIED', json.dumps(bad), flush=True)
    status = 'FAILED' if fails else 'VERIFIED'
    complete = not a.cells and not a.drop
    cert = dict(format='lemma4-exact-1', status=status, complete_shard=complete, margin=a.margin, drop=a.drop, shard=a.shard, of=a.of,
                cells=cells, n_leaves=len(leaves), evaluations=ev, inner_nodes=nodes, sha256=leaf_hash(leaves), failures=fails, leaves=leaves)
    os.makedirs(a.out, exist_ok=True)
    fn = os.path.join(a.out, 'shard_%04d_of_%04d.json' % (a.shard, a.of))
    with open(fn+'.tmp', 'w') as f: json.dump(cert, f, separators=(',', ':'))
    os.replace(fn+'.tmp', fn)
    dt = time.time()-t0
    print('%s shard %d/%d: leaves %d, inner %d, evaluations %d, %.1f s, sha256 %s' % (status, a.shard, a.of, len(leaves), nodes, ev, dt, cert['sha256']))
    sys.exit(1 if fails else 0)
