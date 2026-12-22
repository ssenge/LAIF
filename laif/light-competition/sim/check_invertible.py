"""Lognormal growth, closed canopy: the matrix A_ij = int q(s-x_i) |phi'(B)| G(s-x_j) ds of the linearized equilibrium
conditions has positive determinant for every community of distinct traits, and with the shifted light profile of
the similarity theorem the slope f'(x_k) is negative for every species k. 30-digit arithmetic, random traits and crown masses."""
import random
from mpmath import mp, mpf, quad, npdf, ncdf, matrix, det, lu_solve, inf
mp.dps = 30
random.seed(1)

def gauss_nodes(a, b, n=240):                      # composite trapezoid: spectrally accurate for smooth decaying integrands
    h = (b - a) / n
    return [a + i * h for i in range(n + 1)], h

ndet = nslope = 0; mindet = inf
for case in range(40):
    n = random.randint(1, 5)
    x = sorted(mpf(random.uniform(-2.5, 2.5)) for _ in range(n))          # traits in units of tau, distinct
    if any(b - a < 0.15 for a, b in zip(x, x[1:])): continue
    m = [mpf(random.uniform(0.3, 6)) for _ in range(n)]
    if sum(m) <= 1.05: continue                                           # canopy closes: B(-inf) = sum m > T^-gamma = 1
    B = lambda s: sum(mi * ncdf(xi - s) for mi, xi in zip(m, x))
    lo, hi = mpf(-12), mpf(12)                                            # end of the closed canopy, B(s*) = 1
    for _ in range(100):
        mid = (lo + hi) / 2
        if B(mid) > 1: lo = mid
        else: hi = mid
    s, h = gauss_nodes(mpf(-12), lo, 400)
    w = [h * (mpf(1) / 2 if i in (0, len(s) - 1) else 1) / B(t) ** 2 for i, t in enumerate(s)]   # |phi'| = 1/B^2
    A = matrix(n, n)
    Q = [[npdf(t - xi) for t in s] for xi in x]; G = [[ncdf(xi - t) for t in s] for xi in x]
    for i in range(n):
        for j in range(n): A[i, j] = sum(a * b * c for a, b, c in zip(w, Q[i], G[j]))
    d = det(A); ndet += 1; mindet = min(mindet, d)
    assert d > 0, (x, m, d)
    for k in range(n):                                                    # B' = m_k q(.-x_k) + sum c_i G(.-x_i), f(x_i) = 0
        c = lu_solve(A, matrix([-m[k] * sum(a * b * e for a, b, e in zip(w, Q[i], Q[k])) for i in range(n)]))
        Bp = [m[k] * Q[k][t] + sum(c[i] * G[i][t] for i in range(n)) for t in range(len(s))]
        slope = -sum(w[t] * (s[t] - x[k]) * Q[k][t] * Bp[t] for t in range(len(s)))   # J f' at a zero of f
        assert slope < 0, (x, m, k, slope); nslope += 1
print(f"det > 0 in {ndet} communities (smallest {mp.nstr(mindet, 3)}); f'(x_k) < 0 in {nslope} cases")
