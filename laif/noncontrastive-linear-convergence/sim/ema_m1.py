"""Linear EMA flow of 2507.01028 eq. (5), m = 1: a' = -(B^T R + lam a), B' = -(R a^T + lam B), c' = kappa (a - c),
R = rho B a - tau c. Checks: D = B^T B - a a^T = exp(-2 lam t) D(0); u = (w.a_hat)/|a| on D = 0 is nondecreasing once
p = c.a_hat >= 0; random trials (Sec. 4.3 law, kappa ~ U[0.05, 1]) all converge to 0 or to S2 with c = a."""
import numpy as np
from scipy.integrate import solve_ivp
rng = np.random.default_rng(1)
def field(a, B, c, rho, tau, lam, kap):
    R = rho * B @ a - tau * c
    return -(B.T @ R + lam * a), -(np.outer(R, a) + lam * B), kap * (a - c)
def run(z0, n, prm, T, te=None):
    def f(t, z):
        a, B, c = z[:n], z[n:n+n*n].reshape(n, n), z[n+n*n:]
        da, dB, dc = field(a, B, c, *prm); return np.concatenate([da, dB.ravel(), dc])
    return solve_ivp(f, (0, T), z0, method="LSODA", rtol=1e-10, atol=1e-12, t_eval=te), f

# 1. exact D law
n, prm = 3, (2.0, 1.5, 0.05, 0.3)
a, B, c = rng.normal(size=n), rng.normal(size=(n, n)), rng.normal(size=n)
sol, f = run(np.concatenate([a, B.ravel(), c]), n, prm, 6.0, [6.0]); z = sol.y[:, -1]
a1, B1 = z[:n], z[n:n+n*n].reshape(n, n)
assert np.allclose(B1.T @ B1 - np.outer(a1, a1), np.exp(-2 * 0.05 * 6.0) * (B.T @ B - np.outer(a, a)), atol=1e-7)

# 2. on D = 0 with c in span(a) and p >= 0: direction fixed, u nondecreasing
ah = rng.normal(size=n); ah /= np.linalg.norm(ah); r0 = 0.5
w = rng.normal(size=n); w *= r0 / np.linalg.norm(w)
z0 = np.concatenate([r0 * ah, np.outer(w, ah).ravel(), 0.2 * ah])
te = np.linspace(0, 40, 400); sol, f = run(z0, n, prm, 40, te)
A_ = sol.y[:n].T; Bs = sol.y[n:n+n*n].T.reshape(-1, n, n)
r = np.linalg.norm(A_, axis=1); assert np.allclose(np.abs(A_ @ ah), r, atol=1e-8)
u = np.einsum("i,kij,j->k", ah, Bs, ah) / r
assert (np.diff(u) > -1e-9).all(); print("u from", u[0].round(3), "to", u[-1].round(6))

# 3. random trials
K, hits = 150, {"0": 0, "S2": 0}
for k in range(K):
    rho, tau, lam, kap = rng.uniform(0, 3), rng.uniform(-1, 1), rng.uniform(0.01, 0.1), rng.uniform(0.05, 1)
    n = 2; z0 = rng.normal(size=n + n * n + n)
    sol, f = run(z0, n, (rho, tau, lam, kap), 3000, [3000]); z = sol.y[:, -1]
    ra, cdiff = np.linalg.norm(z[:n]), np.linalg.norm(z[:n] - z[n+n*n:])
    Delta = tau**2 - 4 * rho * lam; r2 = (abs(tau) + np.sqrt(max(Delta, 0))) / (2 * rho)
    if ra < 1e-5: hits["0"] += 1
    else:
        assert Delta >= 0 and abs(ra - r2) < 1e-5 * max(1, r2) and cdiff < 1e-6, (k, ra, r2, cdiff, np.linalg.norm(f(0, z)))
        hits["S2"] += 1
print(hits, "all checks passed")
