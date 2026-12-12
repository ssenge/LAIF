"""Approximate degree of OR_N (symmetric, univariate): LP for the least error eps_D of a degree-D polynomial with
|q(0)| <= eps, |q(k) - 1| <= eps (k = 1..N). Asserts (1/2) ln K_D <= ln(1/eps_D - 1) <= (1/2) ln(N K_D),
K_D = prod_{i=1}^{D+1} (N+i)/(N+1-i) - 1. Prints N, D, ln(1/eps_D), the two bounds."""
import sys, numpy as np
from math import log, prod
from scipy.optimize import linprog

def eps_D(N, D):
    x = np.arange(0, N + 1, dtype=float); t = 2 * x / N - 1
    V = np.polynomial.chebyshev.chebvander(t, D)            # rows x = 0..N
    Q, _ = np.linalg.qr(V[1:]); B = np.vstack([V[0] @ np.linalg.lstsq(V[1:], Q, rcond=None)[0], Q])
    n = B.shape[1]; c = np.r_[np.zeros(n), 1.0]
    tgt = np.r_[0.0, np.ones(N)]
    A = np.vstack([np.c_[B, -np.ones(N + 1)], np.c_[-B, -np.ones(N + 1)]]); b = np.r_[tgt, -tgt]
    r = linprog(c, A_ub=A, b_ub=b, bounds=[(None, None)] * n + [(0, None)], method="highs")
    assert r.status == 0
    return r.x[-1]

if __name__ == "__main__":
    for N in map(int, sys.argv[1:]):
        for D in range(1, min(N - 1, 40) + 1, max(1, N // 12)):
            e = eps_D(N, D); K = prod((N + i) / (N + 1 - i) for i in range(1, D + 2)) - 1
            lo, hi, v = 0.5 * log(K), 0.5 * log(N * K), log(1 / e - 1)
            assert lo - 1e-6 <= v <= hi + 1e-6, (N, D, lo, v, hi)
            print(N, D, round(log(1 / e), 4), round(lo, 4), round(hi, 4))
    print("sandwich ok")
