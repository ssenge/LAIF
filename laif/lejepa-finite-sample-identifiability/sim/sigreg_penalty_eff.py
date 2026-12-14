"""Lane (2): efficiency of LeJEPA with a SIGReg penalty at fixed lambda, along a law-preserving deformation.

Pairs x, x' ~ N(0, I_2) with correlation rho. Class h_{a,theta}(x) = a Phi_theta(x), Phi_theta the flow of
v = (x1 x2, 1 - x1^2), which preserves N(0, I) exactly (a linear class x + theta v is law-preserving only to first
order, and then the penalty shrinks theta towards 0 whatever the truth)
(div_gamma v = 0, |v|^2 = 3, Hermite degree 2, x.v = x2). Truth theta = 0.
(A) penalized: min_{a,theta} (1/n) sum |h - h'|^2 + lam S_n(h), S_n a sliced Epps-Pulley statistic (8 directions,
    weight exp(-t^2/2) on 21 nodes in [-4, 4]), averaged over the two views.
(B) normalized: min_theta (1/n) sum [|h - h'|^2 - (1 - rho)(|h|^2 + |h'|^2)] at a = 1.
n Var(theta_hat) I -> 1 for (B), and to the first-order value of sigreg_influence.py for (A); I = 6 rho^2 / (1 + rho).
Small lam (here lam <= 10) gives the collapsed head a = 0.
"""
import sys, numpy as np
from scipy.optimize import minimize, minimize_scalar
U = np.stack([np.cos(np.pi * np.arange(8) / 8), np.sin(np.pi * np.arange(8) / 8)], 1)
T = np.linspace(-4, 4, 21); WT = np.exp(-T ** 2 / 2) * (T[1] - T[0])

def v(x): return np.stack([x[:, 0] * x[:, 1], 1 - x[:, 0] ** 2], 1)

def flow(x, th, steps=8):
    dt = th / steps
    for _ in range(steps):
        k1 = v(x); k2 = v(x + dt / 2 * k1); k3 = v(x + dt / 2 * k2); k4 = v(x + dt * k3)
        x = x + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    return x

def S(h):
    p = (h @ U.T)[:, :, None] * T                     # n x dirs x t
    re, im = np.cos(p).mean(0), np.sin(p).mean(0)
    return (((re - np.exp(-T ** 2 / 2)) ** 2 + im ** 2) * WT).sum(1).mean()

def fit(x, xp, rho, lam):
    vx, vxp = v(x), v(xp)
    def LA(p):
        a, th = p; h, hp = a * flow(x, th), a * flow(xp, th)
        return ((h - hp) ** 2).sum(1).mean() + lam * (S(h) + S(hp)) / 2
    A = minimize(LA, [1.0, 0.0], method="Nelder-Mead", options=dict(xatol=1e-7, fatol=1e-12, maxiter=2000)).x
    def LB(th):
        h, hp = flow(x, th), flow(xp, th)
        return (((h - hp) ** 2).sum(1) - (1 - rho) * ((h ** 2).sum(1) + (hp ** 2).sum(1))).mean()
    B = minimize_scalar(LB, bounds=(-1, 1), method="bounded", options=dict(xatol=1e-9)).x
    return A, B

if __name__ == "__main__":
    # n = 4000, 400 repetitions: penalized against normalized, paired; first-order prediction 1.081 (lam 30), 1.099 (lam 100)
    rng = np.random.default_rng(3); rho = 0.5; I = 6 * rho ** 2 / (1 + rho)
    n, reps = 4000, int(sys.argv[1]) if len(sys.argv) > 1 else 400
    for lam, pred in ((30.0, 1.081), (100.0, 1.099)):
        tA, tB = [], []
        for _ in range(reps):
            x = rng.standard_normal((n, 2)); xp = rho * x + np.sqrt(1 - rho ** 2) * rng.standard_normal((n, 2))
            A, B = fit(x, xp, rho, lam); tA.append(A[1]); tB.append(B)
        tA, tB = np.array(tA), np.array(tB)
        bs = np.array([np.var(tA[i]) / np.var(tB[i]) for i in rng.integers(0, reps, (2000, reps))])
        lo, hi = np.quantile(bs, [0.05, 0.95])
        print("lam %5.1f: n Var I penalized %.3f normalized %.3f, ratio %.3f (bootstrap 90%%: %.3f-%.3f), predicted %.3f"
              % (lam, n * tA.var() * I, n * tB.var() * I, tA.var() / tB.var(), lo, hi, pred), flush=True)
        assert abs(n * tB.var() * I - 1) < 0.2 and lo > 1 and lo < pred + 0.03
    print("ok")
