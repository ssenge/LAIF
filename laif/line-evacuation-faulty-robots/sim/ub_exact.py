"""Exact ratio of a self-similar three-robot schedule: robots X, k X, k^2 X (paths scaled in space and time), X(s t) = s X(t), s = k^3.
Usage: python3 ub_exact.py FILE   (line 1: k; line 2: turning points y_0 .. y_{K-1} of one period, decimals)."""
import sys
from fractions import Fraction as F
def ratio(k, y):
    s, K = k**3, len(y); tot = sum(abs((y[i+1] if i+1 < K else s*y[0])-y[i]) for i in range(K)); t0 = tot/(s-1)
    base = [];  t = t0
    for i in range(K): base.append((t, y[i])); t += abs((y[i+1] if i+1 < K else s*y[0])-y[i])
    assert t == s*t0 and t0 >= abs(y[0])                   # always moving, starts at 0
    R = [[(a*s**n*k**j, b*s**n*k**j) for n in range(-4, 6) for a, b in base] for j in range(3)]
    def recs(P, e):                                        # (lo, hi, clock) of first visits
        m, out = F(0), []
        for (a, b), (c, d) in zip(P, P[1:]):
            if e*d > m: out.append((max(m, F(0)), e*d, (c-e*d)/2)); m = e*d
        return out
    def pos(P, t):
        lo, hi = 0, len(P)-1; assert P[0][0] <= t < P[hi][0]
        while hi-lo > 1:
            m = (lo+hi)//2; lo, hi = (m, hi) if P[m][0] <= t else (lo, m)
        return P[lo][1]+(1 if P[hi][1] > P[lo][1] else -1)*(t-P[lo][0])
    best = (F(0), None)
    for e in (1, -1):
        rec = [recs(P, e) for P in R]
        cuts = sorted({F(1), k} | {h for q in rec for _, h, _ in q if 1 < h < k})   # one period of the triple: [1, k)
        for u, v in zip(cuts, cuts[1:]):                   # clocks constant on (u, v]
            c = [next(cl for l, h, cl in q if l <= u and v <= h) for q in rec]
            o = sorted(range(3), key=lambda j: c[j]); c2, P3 = c[o[1]], R[o[2]]
            inner = sorted({u, v} | {t-2*c2 for t, _ in P3 if u < t-2*c2 < v})      # target y, T_2 = y+2 c2; E is linear between these levels
            for y0 in inner:
                T = y0+2*c2; E = T+abs(y0-e*pos(P3, T)); best = max(best, (E/y0, (e, y0)), key=lambda z: z[0])
    return best
if __name__ == '__main__':
    L = open(sys.argv[1]).read().split('\n'); k = F(L[0].strip()); y = [F(z) for z in L[1].split()]
    r, w = ratio(k, y); print('ratio = %.12f  at' % r, w[0], '%.9f' % w[1]); print('ratio <= 7.4311:', r <= F(74311, 10000), ' ratio < 7.437011:', r < F(7437011, 1000000))
