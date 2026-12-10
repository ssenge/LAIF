"""Isotropic SG flow, general m (exploratory check before writing the theorem).
(i)  Sigma = rho I, Sigma_yx symmetric (any): the antisymmetric part K = B - B^T obeys
     (|K|^2/2)' = -lam |K|^2 - rho <K, B P - P B^T>, P = A A^T, and <K, B P - P B^T> >= 0 when D = 0; along full trajectories
     |K(t)| e^{lam t} stays bounded by C sqrt(1 + t).
(ii) Sigma_yx = tau I: every run converges; B_inf symmetric with eigenvalues in {0, r1, r2}, A A^T = B^2."""
import numpy as np
from scipy.integrate import solve_ivp
rng = np.random.default_rng(4)
def mk(n, m, S, Yx, lam):
    def f(t, z):
        A, B = z[:n*m].reshape(n, m), z[n*m:].reshape(n, n); R = B @ A @ S - A @ Yx
        return np.concatenate([(-(B.T @ R + lam * A)).ravel(), (-(R @ A.T + lam * B)).ravel()])
    return f
# identity and sign on D = 0
for _ in range(500):
    n, m = 5, 3; A = rng.normal(size=(n, m)); Q, _ = np.linalg.qr(rng.normal(size=(n, n)))
    w, V = np.linalg.eigh(A @ A.T); B = Q @ (V * np.sqrt(np.clip(w, 0, None))) @ V.T
    rho, lam = 1.3, 0.07; L = rng.normal(size=(m, m)); Yx = L + L.T
    z = np.concatenate([A.ravel(), B.ravel()]); dz = mk(n, m, rho * np.eye(m), Yx, lam)(0, z)
    dB = dz[n*m:].reshape(n, n); K = B - B.T; P = A @ A.T
    lhs = np.sum(K * (dB - dB.T))      # (|K|^2/2)'
    rhs = -lam * np.sum(K * K) - rho * np.sum(K * (B @ P - P @ B.T))
    assert abs(lhs - rhs) < 1e-8 * max(1, abs(lhs))
    assert np.sum(K * (B @ P - P @ B.T)) >= -1e-9          # nonnegative on D = 0
print("(i) identity and sign on D = 0: ok (500 states)")
# full trajectories, Sigma_yx symmetric indefinite
for trial in range(6):
    n, m = 5, 3; rho, lam = rng.uniform(0.5, 2), rng.uniform(0.05, 0.15); L = rng.normal(size=(m, m)); Yx = L + L.T
    z0 = np.concatenate([rng.normal(size=n*m), rng.normal(size=n*n)]); T = 60
    sol = solve_ivp(mk(n, m, rho * np.eye(m), Yx, lam), (0, T), z0, method="LSODA", rtol=1e-10, atol=1e-12, t_eval=np.linspace(0, T, 61))
    Ks = np.array([np.linalg.norm(z[n*m:].reshape(n, n) - z[n*m:].reshape(n, n).T) for z in sol.y.T])
    ratio = Ks * np.exp(lam * sol.t) / np.sqrt(1 + sol.t)
    assert ratio[-1] <= 3 * ratio[:10].max() + 1e-9, ratio
print("(i) full trajectories: |K| e^{lam t}/sqrt(1+t) bounded (6 runs)")
# (ii) Sigma_yx = tau I: convergence and limit structure
cnt = {}
for trial in range(40):
    n, m = rng.integers(2, 6), 0; m = rng.integers(1, n + 1)
    rho, tau, lam = rng.uniform(0.3, 3), rng.uniform(0.2, 1.5) * rng.choice([-1, 1]), rng.uniform(0.02, 0.1)
    f = mk(n, m, rho * np.eye(m), tau * np.eye(m), lam)
    sol = solve_ivp(f, (0, 1500), rng.normal(size=n*m + n*n), method="LSODA", rtol=1e-10, atol=1e-12, t_eval=[1500])
    z = sol.y[:, -1]; A, B = z[:n*m].reshape(n, m), z[n*m:].reshape(n, n)
    assert np.linalg.norm(f(0, z)) < 1e-7 and np.linalg.norm(B - B.T) < 1e-7 and np.allclose(A @ A.T, B @ B, atol=1e-6)
    D = tau**2 - 4 * rho * lam; roots = [0.0] + ([(abs(tau) - np.sqrt(D)) / (2 * rho), (abs(tau) + np.sqrt(D)) / (2 * rho)] if D > 0 else [])
    ev = np.linalg.eigvalsh(np.sign(tau) * B)
    assert all(min(abs(e - r) for r in roots) < 1e-5 for e in ev), (ev, roots)
    k = tuple(sorted(int(np.argmin([abs(e - r) for r in roots])) for e in ev)); cnt[k] = cnt.get(k, 0) + 1
print("(ii) 40 runs converged; sign(tau) B symmetric PSD with eigenvalues in {0, r1, r2}; never r1:",
      all(1 not in k for k in cnt), "patterns:", len(cnt))

# (iii) an equilibrium with eigenvalues (r2, r1, 0), n = 3, m = 2: the full Jacobian has a positive eigenvalue
n, m, rho, tau, lam = 3, 2, 1.5, 1.2, 0.08; Dl = tau**2 - 4 * rho * lam
r1, r2 = (tau - np.sqrt(Dl)) / (2 * rho), (tau + np.sqrt(Dl)) / (2 * rho)
B = np.diag([r2, r1, 0.0]); A = np.zeros((n, m)); A[0, 0], A[1, 1] = r2, r1
f = mk(n, m, rho * np.eye(m), tau * np.eye(m), lam); z0 = np.concatenate([A.ravel(), B.ravel()]); h = 1e-6
assert np.linalg.norm(f(0, z0)) < 1e-12
J = np.stack([(f(0, z0 + h * e) - f(0, z0 - h * e)) / (2 * h) for e in np.eye(len(z0))], axis=1)
mx = np.linalg.eigvals(J).real.max()
M2 = np.array([[0, -(2 * rho * r1 - tau) * r1], [-2 * (rho * r1 - tau) * r1, -(rho * r1**2 + lam)]])
assert mx > 1e-6 and abs(mx - np.linalg.eigvals(M2).real.max()) < 1e-6
print("(iii) equilibrium with an r1 eigenvalue: positive Jacobian eigenvalue", round(mx, 5), "= that of the m = 1 subsystem")
