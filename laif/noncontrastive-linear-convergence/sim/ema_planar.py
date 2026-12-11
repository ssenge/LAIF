"""Checks for Proposition 3 (EMA flow, m = 1).

1. On u = 1 the planar system r' = r(tau p - rho r^2 - lam), p' = kappa (r - p) has equilibria (r_i, r_i) with
   rho r^2 - tau r + lam = 0; the Jacobian has det = kappa r (2 rho r - tau): negative at r_1 (saddle), positive at r_2
   with negative trace (attractor).
2. Box bound: for the full EMA flow, max(|a|, |c|) never exceeds max(R, |a(0)|, |c(0)|), with R from the comparison
   inequality, on random starts.
"""
import numpy as np
from scipy.integrate import solve_ivp

rng = np.random.default_rng(3)

for _ in range(200):
    rho, tau, lam, kap = rng.uniform(0.2, 2), rng.uniform(0.5, 3), rng.uniform(0.01, 0.5), rng.uniform(0.1, 3)
    disc = tau ** 2 - 4 * rho * lam
    if disc <= 1e-6:
        continue
    r1, r2 = (tau - np.sqrt(disc)) / (2 * rho), (tau + np.sqrt(disc)) / (2 * rho)
    for r, sgn in ((r1, -1), (r2, 1)):
        J = np.array([[-2 * rho * r ** 2, tau * r], [kap, -kap]])
        assert abs(np.linalg.det(J) - kap * r * (2 * rho * r - tau)) < 1e-9
        assert np.sign(np.linalg.det(J)) == sgn
        if sgn > 0:
            assert np.trace(J) < 0

def field(t, y, n, rho, tau, lam, kap):
    a, B, c = y[:n], y[n:n + n * n].reshape(n, n), y[n + n * n:]
    R = rho * B @ a - tau * c
    return np.concatenate([-(B.T @ R + lam * a), -(np.outer(R, a) + lam * B).ravel(), kap * (a - c)])

for trial in range(30):
    n = int(rng.integers(2, 5))
    rho, tau, lam, kap = rng.uniform(0.2, 2), rng.uniform(-3, 3), rng.uniform(0.05, 0.5), rng.uniform(0.1, 3)
    a, B, c = rng.normal(size=n) * 2, rng.normal(size=(n, n)) * 2, rng.normal(size=n) * 2
    d0 = np.linalg.norm(B.T @ B - np.outer(a, a), 2)
    R = 1.0
    while -rho * R ** 4 + rho * d0 * R ** 2 + abs(tau) * R ** 2 * np.sqrt(R ** 2 + d0) >= 0:
        R *= 1.1
    bound = max(R, np.linalg.norm(a), np.linalg.norm(c))
    sol = solve_ivp(field, (0, 200), np.concatenate([a, B.ravel(), c]), args=(n, rho, tau, lam, kap),
                    rtol=1e-8, atol=1e-10, dense_output=True)
    Y = sol.y
    m = np.maximum(np.linalg.norm(Y[:n], axis=0), np.linalg.norm(Y[n + n * n:], axis=0))
    assert m.max() <= bound * (1 + 1e-6), (trial, m.max(), bound)
    v = np.linalg.norm(field(0, Y[:, -1], n, rho, tau, lam, kap))
    assert v < 1e-4, (trial, v)
print("ema_planar: Jacobian signs on 200 parameter sets, box bound and convergence on 30 runs: ok")
