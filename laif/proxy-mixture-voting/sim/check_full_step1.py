# Step 1 of FULL_RULE.md: compare the full condition with the exact worst metric (linear program over all consistent pseudometrics) on small profiles.
# For every ordered pair (i,j): lam* = least lam >= 1 for which (i,j) is not fully bad; checked: max SC(j)/SC(i) <= 1 + 2 lam*.
import random, sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from full_crit import pair
from mixture import pair_crit

def worst(rk, m, i, j):
    """max SC(j) with SC(i) = 1 over d(v,c) >= 0, consistent, d(v,a) <= d(v,b)+d(u,b)+d(u,a)"""
    n = len(rk); ix = lambda v, c: v*m+c; A = []; b = []
    def le(plus, minus):
        r = np.zeros(n*m)
        for x in plus: r[x] += 1
        for x in minus: r[x] -= 1
        A.append(r); b.append(0)
    for v in range(n):
        for a, c in zip(rk[v], rk[v][1:]): le([ix(v, a)], [ix(v, c)])
        for u in range(n):
            for a in range(m):
                for c in range(m):
                    if u != v and a != c: le([ix(v, a)], [ix(v, c), ix(u, c), ix(u, a)])
    cost = np.zeros(n*m); eq = np.zeros(n*m)
    for v in range(n): cost[ix(v, j)] = -1; eq[ix(v, i)] = 1
    s = linprog(cost, A_ub=np.array(A), b_ub=b, A_eq=[eq], b_eq=[1], method='highs')
    return -s.fun if s.status == 0 else np.inf

MX = 'mixture' in sys.argv     # mixture: Theorem F4 instead (least lam >= 0 at which the pair is mixture-good), only pairs where it is better than the full condition
ST = 'strict' in sys.argv      # strict: only pairs where the full condition is strictly better than the path condition
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1); cnt = 0; tight = 0; gain = 0; gap = 9
for _ in range(int(sys.argv[2]) if len(sys.argv) > 2 else 60):
    m = random.choice([5, 6] if ST else [3, 4, 5]); n = random.choice([3, 4, 5, 6, 7] if ST else [2, 3, 4, 5]); rk = [random.sample(range(m), m) for _ in range(n)]
    pos = [{c: r.index(c) for c in range(m)} for r in rk]
    D = [[F(sum(p[b] < p[a] for p in pos), n) for b in range(m)] for a in range(m)]       # D(a,b) = share of voters that prefer b to a
    for i in range(m):
        for j in range(m):
            if i == j: continue
            full = pair(D, i, j, True); path = pair(D, i, j, False)
            if MX:
                lam = pair_crit(np.array(D, float), i, j, 0., 9.)
                if lam > 8.9 or full is not None and lam > float(full)-1e-3: continue
                r = worst(rk, m, i, j); cnt += 1; assert r <= 1+2*lam+1e-5, (rk, i, j, r, lam); tight += r > 1+2*lam-1e-3; gap = min(gap, 1+2*lam-r); continue
            if full is None: continue                    # no finite lam certifies this pair
            if ST and not (path is None or path > max(full, 1)): continue
            lam = max(F(1), full); r = worst(rk, m, i, j); cnt += 1
            assert r <= 1+2*float(lam)+1e-7, (rk, i, j, r, lam)
            tight += r > 1+2*float(lam)-1e-7; gain += path is None or path > max(full, 1); gap = min(gap, 1+2*float(lam)-r)
print('pairs checked', cnt, 'bound attained', tight, 'pairs where the full condition is strictly better than the path condition', gain, 'smallest slack %.2e' % gap)
