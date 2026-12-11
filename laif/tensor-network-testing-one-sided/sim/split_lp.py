"""Checks the splitting lemma behind the classical chain bound.

Setting: X random vector (x_1..x_m) with finite law mu, base vector x, rank r >= 2.
U_x = min over S (S_k contains x_k, |S_k| <= r) of mu(Y leaves S somewhere).
Primal LP: split mu(y) over coordinates k with y_k != x_k (masses p[y,k]), nu_k = induced law
on letters != x_k, theta_k = min over |L| <= r-1 of nu_k(outside L). Lemma: max sum_k theta_k >= U_x / r.
"""
import itertools, sys
import numpy as np
from scipy.optimize import linprog


def U_x(supp, w, x, r, A):
    m = len(x)
    best = 1.0
    choices = [[c for c in itertools.combinations([a for a in range(A) if a != x[k]], r - 1)] for k in range(m)]
    for pick in itertools.product(*choices):
        S = [set(p) | {x[k]} for k, p in enumerate(pick)]
        leave = sum(wi for y, wi in zip(supp, w) if any(y[k] not in S[k] for k in range(m)))
        best = min(best, leave)
    return best


def lp_split(supp, w, x, r, A):
    m = len(x)
    var = [(i, k) for i, y in enumerate(supp) for k in range(m) if y[k] != x[k]]
    nv = len(var) + m  # p variables then z_k
    c = np.zeros(nv); c[len(var):] = -1.0
    rows, rhs = [], []
    for k in range(m):  # z_k - nu_k(outside L) <= 0
        letters = [a for a in range(A) if a != x[k]]
        for L in itertools.combinations(letters, r - 1):
            row = np.zeros(nv); row[len(var) + k] = 1.0
            for j, (i, kk) in enumerate(var):
                if kk == k and supp[i][k] not in L:
                    row[j] = -1.0
            rows.append(row); rhs.append(0.0)
    for i in range(len(supp)):  # sum_k p[i,k] <= w_i
        row = np.zeros(nv)
        for j, (ii, kk) in enumerate(var):
            if ii == i:
                row[j] = 1.0
        rows.append(row); rhs.append(w[i])
    res = linprog(c, A_ub=np.array(rows), b_ub=np.array(rhs), bounds=[(0, None)] * nv, method="highs")
    assert res.status == 0
    return -res.fun


def main(trials=300, seed=1):
    rng = np.random.default_rng(seed)
    worst = np.inf
    for t in range(trials):
        r = int(rng.choice([2, 3])); A = r + 1 + int(rng.integers(0, 2)); m = int(rng.integers(2, 5))
        K = int(rng.integers(3, 14))
        supp = [tuple(int(v) for v in rng.integers(0, A, m)) for _ in range(K)]
        if rng.random() < 0.5:  # skewed: a dominant base vector
            supp[0] = (0,) * m
        w = rng.dirichlet(np.full(K, 0.3)); w = w / w.sum()
        x = supp[int(rng.choice(K, p=w))]
        u = U_x(supp, w, x, r, A)
        if u < 1e-9:
            continue
        s = lp_split(supp, w, x, r, A)
        assert s >= u / r - 1e-9, (t, s, u, r)
        worst = min(worst, s / (u / r))
    print(f"split lemma: min (sum theta) / (U_x / r) = {worst:.4f} over {trials} random instances (>= 1 required)")


if __name__ == "__main__":
    main(*(int(a) for a in sys.argv[1:]))
