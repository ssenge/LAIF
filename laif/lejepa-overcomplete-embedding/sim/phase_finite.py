"""Checks for the finite-weight phase picture, N = 1, M = 2. D = sliced MMD^2 with kernel e^{-(a-b)^2/2} (the SIGReg
statistic for the Epps-Pulley weight e^{-t^2/2}, divided by sqrt(2 pi)/2), J = L + mu D.
(1) linear encoders: D(Az) = E_theta g(|A^T theta|^2), g(v) = 1/sqrt(1+2v) - 2/sqrt(2+v) + 1/sqrt 3 (closed form vs sample);
(2) D(P) >= D(delta_0) - tr Cov / M on random laws, and J(h) >= J(0) for mu <= 2 M (1 - rho) (random encoders);
(3) zero encoder is a local minimum along s (z, 0) iff mu < 2 M (1 - rho) / (1 - sqrt 2 / 4);
(4) D*_lin = min_s D(s z, 0) > 0, and an oscillating encoder (z, g(z)) with exact readout has D below it."""
import numpy as np, sys
from scipy.special import ndtr, ndtri
sys.path.insert(0, "sim"); from finite_weight import D, osc
rng = np.random.default_rng(1); M = 2
g = lambda v: 1 / np.sqrt(1 + 2 * v) - 2 / np.sqrt(2 + v) + 1 / np.sqrt(3)
t = (np.arange(4000) + 0.5) * np.pi / 4000
Dlin = lambda s: np.mean(g(s * s * np.cos(t) ** 2))
D0 = g(0.0)
zD = rng.standard_normal(2500)
for s in (0.5, 1.0, 2.0):
    assert abs(D(np.c_[s * zD, 0 * zD]) - Dlin(s)) < 3e-3, s
print(f"(1) closed form matches; D(delta_0) = {D0:.5f}")
for _ in range(30):
    P = rng.normal(size=(5, 2)) * rng.uniform(0.05, 1.5); feats = np.c_[zD, zD ** 2 - 1, np.sin(3 * zD), np.abs(zD), np.tanh(zD)]
    X = feats @ P + rng.normal(size=2) * rng.uniform(0, 1); V = np.trace(np.cov(X.T))
    assert D(X) >= D0 - V / M - 3e-3, (D(X), D0 - V / M)
z = rng.standard_normal(200000)
for rho in (0.9, 0.99):
    zp = rho * z + np.sqrt(1 - rho ** 2) * rng.standard_normal(z.size); mu = 2 * M * (1 - rho)
    for _ in range(15):
        P = rng.normal(size=(5, 2)) * rng.uniform(0.05, 1.5); c = rng.normal(size=2) * rng.uniform(0, 0.5)
        f = lambda x: np.c_[x, x ** 2 - 1, np.sin(3 * x), np.abs(x), np.tanh(x)] @ P + c
        J = np.mean(np.sum((f(zp) - f(z)) ** 2, 1)) + mu * D(f(zD))
        assert J >= mu * D0 - 3e-3, (J, mu * D0)
print("(2) D lower bound and global optimality of h = 0 for mu <= 2M(1-rho): 30 laws, 30 encoders")
a = 0.5 * (1 - np.sqrt(2) / 4)                      # D_lin(s) = D0 - a s^2 + O(s^4)  (E cos^2 = 1/2 = N/M)
for s in (1e-2, 3e-2):
    assert abs((D0 - Dlin(s)) / s ** 2 - a) < 1e-2
rho = 0.99; mul = 2 * (1 - rho) / a                  # J(s) = 2 s^2 (1 - rho) + mu Dlin(s)
Js = lambda mu, s: 2 * s * s * (1 - rho) + mu * Dlin(s)
S = np.linspace(1e-3, 0.3, 300)
assert min(Js(1.02 * mul, s) for s in S) < Js(1.02 * mul, 0) and all(Js(0.98 * mul, s) > Js(0.98 * mul, 0) for s in S[:40])
print(f"(3) local threshold mu_loc = 2M(1-rho)/(1-sqrt2/4) = {mul:.4f} at rho {rho} (2M(1-rho) = {2 * M * (1 - rho):.4f})")
Sg = np.linspace(0, 3, 3001); Dl = np.array([Dlin(s) for s in Sg]); smin = Sg[Dl.argmin()]
Dstar = Dl.min(); print(f"(4) D*_lin = {Dstar:.5f} at s = {smin:.3f}")
best = min((D(osc(K, R)(zD)), K, R) for K in (1, 2, 4, 8) for R in (2, 2.5, 3))
assert best[0] < Dstar / 4, best
print(f"    oscillating encoder (z, g_K,R(z)), K = {best[1]}, R = {best[2]}: D = {best[0]:.5f} (sample floor ~1e-4)")
