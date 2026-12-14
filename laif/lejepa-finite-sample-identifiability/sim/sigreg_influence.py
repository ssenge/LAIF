"""Lane (2): first-order (influence-function) prediction of n Var(theta_hat) I for the SIGReg-penalized estimator.

At the population minimizer a* (where lam dS/da balances the prediction loss) the empirical penalty has a first-order
theta-gradient (1/n) sum infl(x_i), infl(x) = (1/M) sum_u sum_t 2 W_t (phi_a(t) - phi_0(t)) (-sin(t a u.x) t a u.v(x)).
Prediction: n Var I = Var(a^2 g_u + lam (infl(x) + infl(x'))/2) / Var(a^2 g), g the normalized-loss gradient.
"""
import numpy as np
from scipy.optimize import minimize_scalar
from sigreg_penalty_eff import U, T, WT, v
Spop = lambda a: ((np.exp(-a ** 2 * T ** 2 / 2) - np.exp(-T ** 2 / 2)) ** 2 * WT).sum()  # S of N(0, a^2 I)
def infl(y, vy, a):
    out = 0
    for u in U:
        s = y @ u; sv = vy @ u
        out = out + (2 * WT * (np.exp(-a ** 2 * T ** 2 / 2) - np.exp(-T ** 2 / 2)) * (-np.sin(np.outer(s, T) * a)) * np.outer(sv, T) * a).sum(1)
    return out / len(U)

rng = np.random.default_rng(2); N = 400_000
for rho in (0.2, 0.5, 0.9):
    x = rng.standard_normal((N, 2)); xp = rho * x + np.sqrt(1 - rho ** 2) * rng.standard_normal((N, 2))
    vx, vxp = v(x), v(xp)
    g = 2 * ((x - xp) * (vx - vxp)).sum(1) - 2 * (1 - rho) * ((x * vx).sum(1) + (xp * vxp).sum(1))
    gu = 2 * ((x - xp) * (vx - vxp)).sum(1)
    assert abs(gu.var() / g.var() - 4 / 3) < 0.02   # without the penalty term: 1 + Var(2(1 - rho)(x.v + x'.v'))/Var g
    prev = 1.0
    for lam in (30.0, 100.0, 1000.0, 1e5):
        a = minimize_scalar(lambda a: 4 * (1 - rho) * a ** 2 + lam * Spop(a), bounds=(0.3, 1.2), method="bounded",
                            options=dict(xatol=1e-12)).x
        tot = a ** 2 * gu + lam * (infl(x, vx, a) + infl(xp, vxp, a)) / 2
        r = tot.var() / (a ** 2 * g).var()
        print("rho %.1f lam %8.0f 1 - a* %.2e: predicted n Var I = %.3f" % (rho, lam, 1 - a, r), flush=True)
        assert 1.03 < r < 4 / 3 and r > prev - 0.005; prev = r
print("ok")
