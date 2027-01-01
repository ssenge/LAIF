"""The factor V_lambda I_v of Theorem 4 for v2 = (z1 z2, 1 - z1^2), N = 2, by Gauss-Hermite quadrature.

W(t) = exp(-t^2/2) on [-4, 4], M directions at the angles pi j / M. Var R = 2 sum_j (1 + rho^j) |r_j|^2 over the
Hermite degrees j of r."""
from math import factorial, sqrt
import numpy as np
from numpy.polynomial.hermite_e import hermegauss, hermeval
from scipy.optimize import minimize_scalar

K = 40
x, w = hermegauss(80); w = w / w.sum()
H = np.array([hermeval(x, np.eye(K + 1)[k]) / sqrt(factorial(k)) for k in range(K + 1)])
X, Y = np.meshgrid(x, x, indexing="ij"); V = (X * Y, 1 - X ** 2); w2 = np.outer(w, w)
T = np.linspace(-4, 4, 401); WT = np.exp(-T ** 2 / 2) * (T[1] - T[0]); WT[[0, -1]] /= 2
deg = np.add.outer(np.arange(K + 1), np.arange(K + 1))
gap = lambda a: np.exp(-a * a * T * T / 2) - np.exp(-T * T / 2)


def factor(rho, lam, M):
    obj = lambda a: 4 * (1 - rho) * a * a + lam * (gap(a) ** 2 * WT).sum()
    g = np.linspace(0, 2, 2001); i = int(np.argmin([obj(a) for a in g]))
    a = minimize_scalar(obj, bounds=(g[i - 1], g[i + 1]), method="bounded", options=dict(xatol=1e-12)).x
    iota = 0
    for j in range(M):
        u = (np.cos(np.pi * j / M), np.sin(np.pi * j / M))
        iota = iota - 2 * a / M * (u[0] * V[0] + u[1] * V[1]) * (np.sin(a * (u[0] * X + u[1] * Y)[..., None] * T) @ (WT * gap(a) * T))
    r = 2 * a * a * (1 - rho) * Y + lam / 2 * iota          # y . v2(y) = y2
    C = H @ (w2 * r) @ H.T
    return 1 + 2 * ((1 + rho ** deg) * C ** 2).sum() / (a ** 4 * 24 * (1 - rho) ** 2 * (1 + rho))


want = {.2: (1.079, 1.106, 1.122, 1.124), .5: (1.081, 1.099, 1.108, 1.109), .9: (1.123, 1.129, 1.132, 1.132)}
assert abs((w2 * (V[0] ** 2 + V[1] ** 2)).sum() - 3) < 1e-9
for rho, vals in want.items():
    got = [factor(rho, lam, 8) for lam in (30, 100, 1000, 1e5)]
    print("rho %.1f, lambda 30, 100, 1000, 1e5:" % rho, " ".join("%.3f" % f for f in got))
    assert all(abs(f - v) < 6e-4 for f, v in zip(got, vals)) and all(abs(factor(rho, lam, 32) - f) < 1e-4 for lam, f in zip((30, 100, 1000, 1e5), got))
print("factor_quadrature: ok")
