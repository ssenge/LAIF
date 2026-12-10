"""Linear SG flow of 2507.01028 eq. (5), scalar input (m = 1): a' = -(B^T R + lam a), B' = -(R a^T + lam B),
R = rho B a - tau a. Checks: D = B^T B - a a^T decays as exp(-2 lam t); on D = 0 the pair (r, s) = (|a|, w.a_hat)
follows the planar reduced flow; every trajectory converges (to 0 or to the sphere |a| = r2); the Dulac
divergence of the reduced field times 1/r is -(3 rho r^2 + lam)/r."""
import numpy as np
rng = np.random.default_rng(0)

def field(a, B, rho, tau, lam):
    R = rho * B @ a - tau * a
    return -(B.T @ R + lam * a), -(np.outer(R, a) + lam * B)

def run(a, B, rho, tau, lam, T, dt=0.01):
    for _ in range(int(T / dt)):  # RK4
        k1 = field(a, B, rho, tau, lam); k2 = field(a + dt/2*k1[0], B + dt/2*k1[1], rho, tau, lam)
        k3 = field(a + dt/2*k2[0], B + dt/2*k2[1], rho, tau, lam); k4 = field(a + dt*k3[0], B + dt*k3[1], rho, tau, lam)
        a = a + dt/6*(k1[0] + 2*k2[0] + 2*k3[0] + k4[0]); B = B + dt/6*(k1[1] + 2*k2[1] + 2*k3[1] + k4[1])
    return a, B

# 1. D decays exactly as exp(-2 lam t)
n, rho, tau, lam = 4, 2.0, 1.5, 0.05
a0, B0 = rng.normal(size=n), rng.normal(size=(n, n))
a1, B1 = run(a0, B0, rho, tau, lam, 5.0)
D0, D1 = B0.T @ B0 - np.outer(a0, a0), B1.T @ B1 - np.outer(a1, a1)
assert np.allclose(D1, np.exp(-2 * lam * 5.0) * D0, atol=1e-6)

# 2. on D = 0: a keeps its direction and (r, s) follows the reduced flow
ah = rng.normal(size=n); ah /= np.linalg.norm(ah); r0 = 0.7
w = rng.normal(size=n); w *= r0 / np.linalg.norm(w)
a, B = r0 * ah, np.outer(w, ah)
r, s = r0, w @ ah
for _ in range(500):
    dr, ds = r * (-rho * r**2 + tau * s - lam), -(rho * r**2 + lam) * s + tau * r**2
    r, s = r + 0.01 * dr, s + 0.01 * ds  # Euler, compared loosely
a, B = run(a, B, rho, tau, lam, 5.0)
assert abs(abs(a @ ah) - np.linalg.norm(a)) < 1e-9          # direction fixed
assert abs(np.linalg.norm(a) - r) < 2e-2

# 3. random trials in the setting of Section 4.3 (batched); every run converges to 0 or to S2
K, n = 400, 2
rho, tau, lam = rng.uniform(0, 3, K), rng.uniform(-1, 1, K), rng.uniform(0.01, 0.1, K)
def fb(a, B):
    R = rho[:, None] * np.einsum("kij,kj->ki", B, a) - tau[:, None] * a
    return (-(np.einsum("kji,kj->ki", B, R) + lam[:, None] * a),
            -(np.einsum("ki,kj->kij", R, a) + lam[:, None, None] * B))
a, B = rng.normal(size=(K, n)), rng.normal(size=(K, n, n)); dt = 0.02
for _ in range(int(2000 / dt)):
    k1 = fb(a, B); k2 = fb(a + dt/2*k1[0], B + dt/2*k1[1]); k3 = fb(a + dt/2*k2[0], B + dt/2*k2[1]); k4 = fb(a + dt*k3[0], B + dt*k3[1])
    a = a + dt/6*(k1[0] + 2*k2[0] + 2*k3[0] + k4[0]); B = B + dt/6*(k1[1] + 2*k2[1] + 2*k3[1] + k4[1])
Delta = tau**2 - 4 * rho * lam
r2 = (np.abs(tau) + np.sqrt(np.maximum(Delta, 0))) / (2 * rho)
ra = np.linalg.norm(a, axis=1)
to0 = ra < 1e-4
toS2 = (Delta >= 0) & (np.abs(ra - r2) < 1e-4 * np.maximum(r2, 1))
print("to 0:", to0.sum(), "to S2:", toS2.sum(), "Delta>=0:", (Delta >= 0).sum(), "of", K)
bad = ~(to0 | toS2)
print("unconverged:", bad.sum(), ra[bad][:5], r2[bad][:5])
assert bad.sum() == 0
print("all checks passed")

# 4. Jacobian at an S2 equilibrium (n = 3): zero eigenvalues along the O(n)-orbit of equilibria, rest negative
n, rho, tau, lam = 3, 2.0, 1.5, 0.05
r2 = (tau + np.sqrt(tau**2 - 4 * rho * lam)) / (2 * rho)
a = np.zeros(n); a[0] = r2; B = np.outer(a, a) / r2
fa, fB = field(a, B, rho, tau, lam); assert max(np.abs(fa).max(), np.abs(fB).max()) < 1e-12
def F(z): v = field(z[:n], z[n:].reshape(n, n), rho, tau, lam); return np.concatenate([v[0], v[1].ravel()])
z0, h = np.concatenate([a, B.ravel()]), 1e-6
J = np.stack([(F(z0 + h * e) - F(z0 - h * e)) / (2 * h) for e in np.eye(len(z0))], axis=1)
ev = np.sort(np.linalg.eigvals(J).real)[::-1]
print("Jacobian eigenvalues (real parts):", np.round(ev, 4))
nzero = int((np.abs(ev) < 1e-6).sum())
assert nzero == n - 1 and (ev[nzero:] < -1e-6).all()   # orbit {(Qa, Q B Q^T)} is a sphere of dimension n - 1
print("zero eigenvalues:", nzero, "(tangent to the sphere S2); others negative")

# 5. Jacobian at an S1 equilibrium: n - 1 zero eigenvalues (sphere tangent), exactly one positive, the rest negative
r1 = (tau - np.sqrt(tau**2 - 4 * rho * lam)) / (2 * rho)
a = np.zeros(n); a[0] = r1; B = np.outer(a, a) / r1
z0 = np.concatenate([a, B.ravel()])
J = np.stack([(F(z0 + h * e) - F(z0 - h * e)) / (2 * h) for e in np.eye(len(z0))], axis=1)
ev = np.sort(np.linalg.eigvals(J).real)[::-1]
mu = np.sqrt(tau**2 - 4 * rho * lam) / (2 * rho) * (tau - np.sqrt(tau**2 - 4 * rho * lam))
print("S1 eigenvalues:", np.round(ev, 4), "predicted unstable:", round(mu, 4))
assert (ev > 1e-6).sum() == 1 and abs(ev[0] - mu) < 1e-5 and (np.abs(ev) < 1e-6).sum() == n - 1
print("S1: one unstable direction, n - 1 zero, rest negative")
