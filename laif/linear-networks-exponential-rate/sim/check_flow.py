"""Gradient flow on small deep linear networks with X = I.

1. Random starts, target of rank 0 or 1 below all widths, two to four layers: the decay rate -f'/f = |grad L|^2 / f
   of the gap f changes by less than 1% while f falls from 1e-12 to 1e-20, and the limit passes the rank test of Theorem 3.
2. Proposition 1: with equal scalar weights the gap follows the exact polynomial formula.
"""
import os
os.environ.update({k: "1" for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS")})
import numpy as np
from scipy.integrate import solve_ivp

def network(d, M):
    cuts = np.cumsum([0] + [a * b for a, b in zip(d[1:], d)])
    layers = lambda x: [x[l:h].reshape(a, b) for l, h, a, b in zip(cuts, cuts[1:], d[1:], d)]
    def calc(x):
        W = layers(x); P = [np.eye(d[0])]; S = [np.eye(d[-1])]
        for w in W: P.append(w @ P[-1])
        for w in reversed(W): S.append(S[-1] @ w)
        S = S[::-1]; E = P[-1] - M
        return P, S, (E * E).sum() / 2, np.concatenate([(s.T @ E @ p.T).ravel() for p, s in zip(P, S[1:])])
    return cuts[-1], calc

def passes_rank_test(P, S, d, r):
    rk = lambda a: np.linalg.matrix_rank(a, tol=1e-6)
    N = len(d) - 1; l = [rk(p) for p in P]; s = [rk(x) for x in S]
    m = [l[i] - l[i + 1] for i in range(N)]; n = [s[i + 1] - s[i] for i in range(N)]
    h = [d[i] - l[i] - s[i] + r for i in range(N + 1)]
    return not any(m[i] * n[j] and all(h[k] > 0 for k in range(i + 1, j + 1)) for i in range(N) for j in range(i + 1, N))

for seed, (d, r) in enumerate([((2, 2, 2), 0), ((2, 2, 2), 1), ((2, 5, 2), 0), ((2, 3, 3), 1),
                               ((2, 2, 2, 2), 0), ((2, 2, 2, 2), 1), ((2, 5, 2, 3), 0), ((3, 2, 3, 2), 1), ((2, 2, 2, 2, 2), 1)], 41):
    M = np.zeros((d[-1], d[0])); M[0, 0] = r
    size, calc = network(d, M)
    x0 = np.random.default_rng(seed).normal(size=size) / np.sqrt(2)
    stop = lambda t, x: calc(x)[2] - 1e-20
    stop.terminal = True
    sol = solve_ivp(lambda t, x: -calc(x)[3], (0, 1e5), x0, method="Radau", rtol=2e-10, atol=2e-12, events=stop)
    assert sol.status == 1
    rate = []
    for level in (1e-12, 1e-16, 1e-20):
        _, _, f, g = next(c for c in map(calc, sol.y.T) if c[2] <= 1.001 * level)
        rate.append(g @ g / f)
    P, S, f, _ = calc(sol.y[:, -1])
    print("widths", d, "target rank", r, "rate at gap 1e-12, 1e-16, 1e-20:", *("%.3g" % q for q in rate))
    assert np.ptp(rate) < 0.01 * rate[-1] and passes_rank_test(P, S, d, r)

for N in (2, 3, 4):
    size, calc = network((1,) * (N + 1), np.zeros((1, 1))); a = 0.8
    sol = solve_ivp(lambda t, x: -calc(x)[3], (0, 1e3), np.full(size, a), rtol=1e-11, atol=1e-13, t_eval=np.geomspace(1, 1e3, 20))
    exact = 0.5 * (a ** (2 - 2 * N) + (2 * N - 2) * sol.t) ** (-N / (N - 1))
    assert np.allclose([calc(x)[2] for x in sol.y.T], exact, rtol=1e-6, atol=0)
print("polynomial decay formula confirmed for two, three and four layers")
