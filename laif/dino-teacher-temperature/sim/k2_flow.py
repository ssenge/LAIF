"""K = 2 DINO head on whitened two-view Gaussian features: check the closed-form flow and its global behaviour.

wdot = (2/tau_s) [ phi(2|w|/tau_t)/tau_t * R w - phi(2|w|/tau_s)/tau_s * w ],  phi(b) = E sigma'(b G).
"""
import numpy as np
from scipy.integrate import solve_ivp

GH_X, GH_W = np.polynomial.hermite_e.hermegauss(200)
GH_W = GH_W / GH_W.sum()

def sig(x):
    return 0.5 * (1 + np.tanh(x / 2))

U = np.linspace(-60, 60, 24001)
SP = sig(U) * (1 - sig(U))

def phi(b):
    """E sigma'(b G): Hermite quadrature for b < 1, substitution u = b g (sigma' decays like e^{-|u|}) for b >= 1."""
    b = np.asarray(b, dtype=float)
    s = sig(np.multiply.outer(np.minimum(b, 1.0), GH_X))
    small = (s * (1 - s)) @ GH_W
    bb = np.maximum(b, 1.0)[..., None]
    large = np.trapezoid(SP * np.exp(-0.5 * (U / bb) ** 2), U, axis=-1) / (np.sqrt(2 * np.pi) * bb[..., 0])
    return np.where(b < 1.0, small, large)

def psi(b):
    return b * phi(b)

def flow(w, R, ts, tt):
    r = np.linalg.norm(w)
    return 2 / ts * (phi(2 * r / tt) / tt * (R @ w) - phi(2 * r / ts) / ts * w)

def mc_grad(w, R, ts, tt, n, rng):
    d = len(w)
    C = np.block([[np.eye(d), R], [R, np.eye(d)]])
    Z = rng.multivariate_normal(np.zeros(2 * d), C, size=n)
    z, zp = Z[:, :d], Z[:, d:]
    diff = sig(2 * zp @ w / tt) - sig(2 * z @ w / ts)
    return 1 / ts * (diff[:, None] * z).mean(0)

def root(rho, ts, tt):
    """positive root of rho psi(2r/tt) = psi(2r/ts) by bisection on log r (assumes a sign change)."""
    f = lambda r: rho * psi(2 * r / tt) - psi(2 * r / ts)
    lo, hi = 1e-6, 1e3
    assert f(lo) > 0 > f(hi)
    for _ in range(200):
        mid = np.sqrt(lo * hi)
        lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    return lo

if __name__ == "__main__":
    rng = np.random.default_rng(0)
    R = np.diag([0.7, 0.5, 0.2])
    ts = 0.1
    # (i) closed form against Monte Carlo
    for tt in (0.04, 0.09):
        w = rng.normal(size=3) * 0.1
        g, m = flow(w, R, ts, tt), mc_grad(w, R, ts, tt, 2_000_000, rng)
        assert np.linalg.norm(g - m) < 0.02 * np.linalg.norm(g) + 1e-3, (g, m)
    print("(i) closed form matches Monte Carlo")
    # (ii) uniqueness condition: psi(kappa b)/psi(b) strictly decreasing in b
    b = np.exp(np.linspace(np.log(1e-3), np.log(1e3), 4000))
    for kappa in (1.01, 1.5, 2.5, 5, 10, 30):
        ratio = psi(kappa * b) / psi(b)
        assert np.all(np.diff(ratio) < 0), kappa
    print("(ii) psi(kappa b)/psi(b) decreasing on [1e-3, 1e3] for kappa in 1.01..30")
    # (iii) global behaviour of the ODE from random inits
    for tt in (0.03, 0.05, 0.065, 0.075, 0.09, 0.12):  # away from the threshold 0.07 (critical slowing down)
        finals = []
        for t in range(5):
            w = rng.normal(size=3) * rng.choice([1e-3, 1.0, 30.0])
            sol = solve_ivp(lambda t, y: flow(y, R, ts, tt), (0, 800), w, rtol=1e-10, atol=1e-12)
            finals.append(sol.y[:, -1])
        rs = [np.linalg.norm(f) for f in finals]
        if tt < 0.7 * ts:
            rstar = root(0.7, ts, tt)
            for f in finals:
                assert abs(np.linalg.norm(f) - rstar) < 1e-3 * rstar + 1e-6 and abs(abs(f[0]) / np.linalg.norm(f) - 1) < 1e-6, (tt, f, rstar)
            print("(iii) tau_t = %.3f: all runs -> +-r* e_1, r* = %.4f" % (tt, rstar))
        else:
            assert max(rs) < 0.05, rs
            print("(iii) tau_t = %.3f: all runs -> 0 (max |w| = %.1e)" % (tt, max(rs)))
    print("ok")
