"""2-D Gaussian world, OU pairs. Whitened ERM (normalized alignment loss, empirical 2x2 whitening) over the span of
orthonormal Hermite features of total degree 1..3 (9 features). Direction u(z) = phi(|z|) J z, phi = r^2 - 4, is the
derivative of the measure-preserving radial rotations T_theta; E||u||^2 = 16 and u is orthogonal to the linear span.
Compare n E <h_hat - Qz, u>^2 / E||u||^2 (ERM error along u) with the van Trees / Cramer-Rao value for the 1-parameter
family x = T_theta(z): n E err_u >= E||u||^2 / I(rho) = 16 / I(rho), I = Fisher information of one pair.
Checks: (a) Fisher info by MC; (b) ERM error along u >= 0.9 * bound (sanity: no estimator beats it) and the
ratio ERM/bound stays bounded for rho in [0.2, 0.98] (rate-optimal in rho)."""
import numpy as np, scipy.linalg as sl
from numpy.polynomial.hermite_e import hermeval
from math import factorial, sqrt
rng = np.random.default_rng(3)
idx = [(a, d - a) for d in (1, 2, 3) for a in range(d, -1, -1)]  # linear features first, in the order (z1, z2)
def he(k, t): return hermeval(t, np.eye(k + 1)[k]) / sqrt(factorial(k))
def feats(z):  # (n, p) per output-independent scalar features
    return np.stack([he(a, z[:, 0]) * he(b, z[:, 1]) for a, b in idx], 1)
J = np.array([[0., -1.], [1., 0.]])
def u(z): r2 = (z * z).sum(1); return (r2 - 4)[:, None] * (z @ J.T)
# coefficients of u in the feature basis (per output), by large MC (features orthonormal)
zz = rng.standard_normal((2_000_000, 2)); Fz = feats(zz); U = u(zz)
Ucoef = Fz.T @ U / len(zz)                                # (p, 2)
assert abs((Ucoef ** 2).sum() - 16) < 0.3, (Ucoef ** 2).sum()
def fisher(rho, n=1_000_000):
    z = rng.standard_normal((n, 2)); zp = rho * z + sqrt(1 - rho ** 2) * rng.standard_normal((n, 2))
    cross = (z * (zp @ J.T)).sum(1); ph = lambda v: (v * v).sum(1) - 4
    return np.mean((rho * cross * (ph(z) - ph(zp)) / (1 - rho ** 2)) ** 2)
def erm_err_u(n, rho):
    z = rng.standard_normal((n, 2)); zp = rho * z + sqrt(1 - rho ** 2) * rng.standard_normal((n, 2))
    F, Fp = feats(z), feats(zp); m = (F.mean(0) + Fp.mean(0)) / 2; F, Fp = F - m, Fp - m
    D = F - Fp; A = D.T @ D / n - (1 - rho) * (F.T @ F + Fp.T @ Fp) / n; S = (F.T @ F + Fp.T @ Fp) / (2 * n)
    w, V = sl.eigh(A, S); C = V[:, :2]                       # h = C^T psi, empirical C^T S C = I
    L = C[:2, :]                                              # linear block (features z1, z2 come first)
    P, _, Rt = np.linalg.svd(L); Q = P @ Rt                   # polar factor
    E = C.copy(); E[:2, :] -= Q                               # h - Qz in coefficients, (p, 2) with outputs as columns
    E2 = E @ Q.T                                              # rotate outputs so that the linear part is ~ identity
    return (np.sum(E2 * Ucoef)) ** 2 / 16
n = 20000
res = {}
for rho in (0.2, 0.5, 0.8, 0.98, 0.999):
    I = fisher(rho); lb = 16 / I
    sim = n * np.mean([erm_err_u(n, rho) for _ in range(150)])
    print(f"rho {rho}: I {I:.3g} (I/rho^2 {I / rho**2:.3g})  bound n*err_u >= {lb:.3g}  ERM {sim:.3g}  ratio {sim / lb:.2f}")
    assert abs(I / rho ** 2 - 32) < 1.6, "I = 32 rho^2 (exact, see NOTES)"
    res[rho] = sim / lb
    assert sim > 0.9 * lb, "ERM cannot beat the Cramer-Rao value"
    assert sim / lb < 1.4, "first-order efficient along u"
assert max(res.values()) < 1.4
print("erm2d_vs_lb: I = 32 rho^2; whitened ERM attains the Cramer-Rao value along u for all rho: ok")
