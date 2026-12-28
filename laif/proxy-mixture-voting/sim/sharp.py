# PROOF.md, "How sharp this is": exact matrices (fractions) with (T) and without a path-unblanketed candidate at 1.111, 1.136, 1.170, 1.195.
# points.json: upper triangles w_ab (a < b) found by search_path.py ... stop. With the argument "real": is the matrix a mixture of rankings (floating point, needs scipy)?
import json, sys
from fractions import Fraction as F
from itertools import permutations
from full_crit import pair
for name, x in json.load(open('points.json')).items():
    lam = F(name); m = next(m for m in range(3, 20) if m*(m-1)//2 == len(x)); it = iter(x); e = F(1, 10**7); w = [[F(0)]*m for _ in range(m)]
    for a in range(m):
        for b in range(a+1, m): w[a][b] = (1-e)*F(round(next(it)*10**9), 10**9)+e/2; w[b][a] = 1-w[a][b]
    assert all(0 <= w[a][b] <= 1 for a in range(m) for b in range(m)) and all(w[a][c] >= w[a][b]+w[b][c]-1 for a, b, c in permutations(range(m), 3))
    D = [[w[b][a] for b in range(m)] for a in range(m)]
    c = [max(pair(D, i, j, False) or F(99) for i in range(m) if i != j) for j in range(m)]; assert min(c) > lam
    print('m =', m, ': (T) holds, no path-unblanketed candidate at', name, '; least critical value %.6f' % min(c), flush=True)
    if 'real' in sys.argv:
        import numpy as np, scipy.sparse as sp
        from scipy.optimize import linprog
        R = np.array(list(permutations(range(m)))); pos = np.argsort(R, axis=1); pr = [(a, b) for a in range(m) for b in range(a+1, m)]
        A = np.array([pos[:, a] < pos[:, b] for a, b in pr]+[np.ones(len(R), bool)], float); k = len(A); b = np.array([float(w[a][b]) for a, b in pr]+[1.])
        s = linprog(np.r_[np.zeros(len(R)), np.ones(2*k)], A_eq=sp.hstack([sp.csr_matrix(A), sp.eye(k), -sp.eye(k)]).tocsc(), b_eq=b, method='highs')
        print('   distance to the mixtures of rankings (floating point) %.2e' % s.fun, flush=True)
