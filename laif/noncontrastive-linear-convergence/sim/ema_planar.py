"""Checks for Proposition 3 (EMA flow, m = 1).

1. On u = 1 the planar system r' = r(tau p - rho r^2 - lam), p' = kappa (r - p) has equilibria (r_i, r_i) with
   rho r^2 - tau r + lam = 0; the Jacobian has det = kappa r (2 rho r - tau): negative at r_1 (saddle), positive at r_2
   with negative trace (attractor).
2. Box bound: for the full EMA flow, max(|a|, |c|) never exceeds max(R, |a(0)|, |c(0)|), with R from the comparison
   inequality, on random starts.
3. Spectrum on S_1 and S_2 (finite differences) for the EMA and SG flows: per direction orthogonal to a_hat
   0, -2 lam, -(rho r^2 + lam) (and -kappa for EMA), -lam on the (n-1)^2 block, and radially -2 lam plus r(tau - 2 rho r)
   (SG) or the eigenvalues of the planar Jacobian (EMA); exactly one positive eigenvalue on S_1, none on S_2.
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

rng = np.random.default_rng(5)
def F(y, n, rho, tau, lam, kap, ema):
    a, B = y[:n], y[n:n+n*n].reshape(n, n)
    c = y[n+n*n:] if ema else a
    R = rho*B@a - tau*c
    out = [-(B.T@R + lam*a), -(np.outer(R, a) + lam*B).ravel()]
    if ema: out.append(kap*(a - c))
    return np.concatenate(out)
for ema in (True, False):
    for _ in range(40):
        n = int(rng.integers(2, 5)); rho, tau, lam, kap = rng.uniform(.3, 2), rng.uniform(.5, 3), rng.uniform(.01, .3), rng.uniform(.1, 3)
        D = tau**2 - 4*rho*lam
        if D < .05: continue
        for i, r in enumerate(((tau-np.sqrt(D))/(2*rho), (tau+np.sqrt(D))/(2*rho))):
            e = np.zeros(n); e[0] = 1
            y = np.concatenate([r*e, (r*np.outer(e, e)).ravel()] + ([r*e] if ema else []))
            N = len(y); J = np.zeros((N, N)); h = 1e-6
            for j in range(N):
                d = np.zeros(N); d[j] = h
                J[:, j] = (F(y+d, n, rho, tau, lam, kap, ema) - F(y-d, n, rho, tau, lam, kap, ema))/(2*h)
            ev = np.sort_complex(np.linalg.eigvals(J))
            pl = np.array([[-2*rho*r**2, tau*r], [kap, -kap]])
            pred = [0]*(n-1) + [-2*lam]*(n-1) + [-(rho*r**2+lam)]*(n-1) + [-lam]*((n-1)**2) + [-2*lam]
            pred += ([-kap]*(n-1) + list(np.linalg.eigvals(pl))) if ema else [r*(tau-2*rho*r)]
            assert np.allclose(np.sort_complex(np.array(pred, complex)), ev, atol=1e-4), (ema, i, ev, sorted(pred))
            npos = sum(ev.real > 1e-6)
            assert npos == (1 if i == 0 else 0)
print("ema_planar: spectra on S1 and S2 match the block formula for the EMA and SG flows: ok")
