"""Exact checks for README.md. (1) crossing lemma, exhaustive over discrete schedules of one edge;
(2) crossing intervals of opposite agents must be disjoint, and optimal makespan on path graphs (BFS over the real model);
(3) recursion r -> 4r/(r+1)."""
import itertools, collections
from fractions import Fraction as F

def lemma(h, q, H):
    # agents A_i, B_i (i=0..q) ready at x_i=i*h/q (t=0); start times ints in [x_i, H); opposite closed intervals [s,s+h] disjoint
    assert h % q == 0
    x = [i*h//q for i in range(q+1)]; n = 0; worst = 10**9
    for a in itertools.product(*[range(v, H) for v in x]):
        free = [s for s in range(H) if all(abs(s-u) > h for u in a)]
        for b in itertools.product(*[[s for s in free if s >= v] for v in x]):
            n += 1
            g = max(max(a[i], b[i]) + h - x[i] for i in range(q+1))
            worst = min(worst, g); assert g >= 3*h - h//q, (a, b)
    return n, worst

def opt(n, ag):
    # path graph 0..n-1; state per agent: None not started, -1 gone, else position. Position at a time includes arrival at t_i.
    k = len(ag); cur = {(None,)*k}; T = 0
    def ok(o, w):
        occ = [p for p in w if p is not None and p >= 0]
        if len(set(occ)) < len(occ): return False
        e = [frozenset((o[i], w[i])) for i in range(k) if o[i] is not None and o[i] >= 0 and w[i] >= 0 and o[i] != w[i]]
        return len(set(e)) == len(e)
    first = True
    while True:
        nxt = set()
        for o in cur:
            opts = []
            for i, p in enumerate(o):
                if p is None: opts.append([None, ag[i][0]])
                elif p == -1 or p == ag[i][1]: opts.append([-1])
                else: opts.append([r for r in (p-1, p, p+1) if 0 <= r < n])
            for w in itertools.product(*opts):
                if ok(o, w):
                    if all(w[i] == -1 or w[i] == ag[i][1] for i in range(k)): return T
                    nxt.add(w)
        cur = nxt; T += 1

if __name__ == '__main__':
    print('lemma', [(p, lemma(*p)) for p in ((1,1,7),(2,1,9),(2,2,9),(4,2,14))])
    assert opt(4, [(0,3),(3,0)]) == 7          # known answer: 1 + sum of distances
    c = 0
    for n, k in ((3,2),(4,2),(5,2),(3,3),(4,3),(3,4)):
        pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
        for ag in itertools.combinations_with_replacement(pairs, k):
            D = max(abs(a-b) for a, b in ag); c += 1
            both = len({a < b for a, b in ag}) == 2
            assert opt(n, ag) <= (2*D if both else D) + k - 1, ag
    for n, r, l in ((3,1,1),(4,1,2),(3,2,2),(5,1,2)):
        assert opt(n, [(0,n-1)]*r + [(n-1,0)]*l) == 2*(n-1) + r + l - 1
    print('path graphs', c)
    r = F(1)
    for _ in range(6): r = 4*r/(r+1); print(r, float(r))
