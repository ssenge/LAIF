"""Exact ERM for 1-D LeJEPA with a whitening constraint over h = c . psi(z), psi = orthonormal Hermite features of
degree 1..K. Empirical normalized loss l~ = (h - h')^2 - (1 - rho)(h^2 + h'^2) is a quadratic form c^T A c; the
empirical whitening constraint is c^T S c = 1 (centred). The ERM is the smallest generalized eigenvector. The error
E(h - s z)^2 = sum_j (c_j - s [j = 1])^2 + (population mean of h)^2 is exact in this basis (s = sign).
Check (median and 90 % quantile over repetitions; rare tail events dominate the mean at n = 3000): n * rho^2 * error stays bounded across rho in [0.1, 0.99] (no blow-up as rho -> 1), and error ~ 1/n."""
import numpy as np, scipy.linalg as sl
from numpy.polynomial.hermite_e import hermeval
from math import factorial, sqrt
rng = np.random.default_rng(2); K = 4
def feats(z): return np.stack([hermeval(z, np.eye(K + 1)[j]) / sqrt(factorial(j)) for j in range(1, K + 1)], 1)
def erm_err(n, rho):
    z = rng.standard_normal(n); zp = rho * z + sqrt(1 - rho ** 2) * rng.standard_normal(n)
    F, Fp = feats(z), feats(zp); m = (F.mean(0) + Fp.mean(0)) / 2; F, Fp = F - m, Fp - m
    D = F - Fp
    A = D.T @ D / n - (1 - rho) * (F.T @ F + Fp.T @ Fp) / n
    S = (F.T @ F + Fp.T @ Fp) / (2 * n)
    w, V = sl.eigh(A, S); c = V[:, 0]; c = c / sqrt(c @ S @ c)
    s = np.sign(c[0]); e = c.copy(); e[0] -= s
    mean_h = -(c @ m)  # population mean of the centred encoder (features have population mean 0)
    return e @ e + mean_h ** 2
res = {}
for rho in (0.1, 0.5, 0.9, 0.99):
    for n in (3000, 30000):
        e = np.array([erm_err(n, rho) for _ in range(120)])
        res[rho, n] = (np.median(e), np.quantile(e, 0.9))
        print(f"rho {rho:5}  n {n:6}  median {res[rho, n][0]:.2e}  q90 {res[rho, n][1]:.2e}  n*rho^2*median {n * rho**2 * res[rho, n][0]:.3g}")
for rho in (0.1, 0.5, 0.9, 0.99):
    for q in (0, 1): assert 5 < res[rho, 3000][q] / res[rho, 30000][q] < 20, ("error ~ 1/n", rho, q)
sc = [30000 * rho ** 2 * res[rho, 30000][0] for rho in (0.1, 0.5, 0.9, 0.99)]
assert max(sc) < 40, sc  # n rho^2 err bounded
assert res[0.99, 30000][0] < 2 * res[0.9, 30000][0] and res[0.99, 30000][1] < 2 * res[0.9, 30000][1], "flat as rho -> 1"
print("erm_rate: median and q90 error ~ 1/n, n rho^2 err bounded, flat as rho -> 1: ok")
