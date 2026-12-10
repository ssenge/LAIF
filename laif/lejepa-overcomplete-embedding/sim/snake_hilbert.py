"""Exploratory: N = 1, M = 2 exactly normal (up to Hilbert resolution) encoder with a linear readout. U = Phi(z) is
cut into K columns of width w = 1/K; each column into K squares of side w, visited in snake order (up, then down);
each square is filled by a Hilbert curve of order p. (a, b) is then uniform on [0,1)^2 and u = Phi^{-1}(a) is close to z.
Compare L(v) with (1 - rho^2)/delta, and the total L with 2 sqrt(1 - rho^2) (Theorem 1)."""
import numpy as np
from scipy.stats import norm
rng = np.random.default_rng(2); S = 300_000; p = 10
def d2xy(n, d):
    x = np.zeros_like(d); y = np.zeros_like(d); t = d.copy(); s = 1
    while s < n:
        rx = 1 & (t // 2); ry = 1 & (t ^ rx)
        sw = ry == 0; fl = sw & (rx == 1)
        x = np.where(fl, s - 1 - x, x); y = np.where(fl, s - 1 - y, y)
        x, y = np.where(sw, y, x), np.where(sw, x, y)
        x = x + s * rx; y = y + s * ry; t //= 4; s *= 2
    return x, y
def enc(U, K):
    n = 2**p; j = np.minimum((U * K).astype(np.int64), K - 1); t = U * K - j
    i = np.minimum((t * K).astype(np.int64), K - 1); s = t * K - i
    d = np.minimum((s * n * n).astype(np.int64), n * n - 1); x, y = d2xy(n, d)
    ii = np.where(j % 2 == 0, i, K - 1 - i)
    a = (j + (x + 0.5) / n) / K; b = (ii + (y + 0.5) / n) / K
    return norm.ppf(a), norm.ppf(b)
for rho in (1 - 1e-8,):
    z = rng.normal(size=S); zp = rho * z + np.sqrt(1 - rho**2) * rng.normal(size=S)
    e2 = 1 - rho**2
    for K in (512, 2048, 8192):
        u, v = enc(norm.cdf(z), K); up, vp = enc(norm.cdf(zp), K)
        delta = np.mean((u - z)**2); Lv = np.mean((vp - v)**2); Lu = np.mean((up - u)**2)
        print(f"1-rho {1-rho:.0e} K {K:4d}: delta {delta:.2e}  L(v) {Lv:.2e}  (1-rho^2)/delta {e2/delta:.2e}  "
              f"ratio {Lv*delta/e2:7.2f}  L(u) {Lu:.2e}  L/(2 sqrt(1-rho^2)) {(Lu+Lv)/(2*np.sqrt(e2)):.2f}")
