"""Forest model of [1] with disturbance (lognormal omega, k = e^{-u}): a patch is a single cohort started at
disturbance; a canopy plant sets seed at rate f C(t) until overtopped or until the patch is disturbed at age tau.
Light response Phi(b) = E_tau[min(tau, b^{-1/gam})^{gam+1}]/(gam+1): periodic disturbance (tau = 1) or random
disturbance (tau exponential with mean 1). Checks: singular strategy, s_xx + s_yy > 0 by the formula of Theorem 5
and by finite differences, and coexistence of x* -+ eps, stable under the generation map N -> N lambda(N)."""
import numpy as np, sys
from scipy.special import erfc, gammainc, gamma as Gam
from scipy.optimize import brentq, fsolve
gam, dl = 2.0, 1.0
def make(regime):
    if regime == "periodic":
        Phi = lambda b: np.minimum(1.0, np.maximum(b, 1e-300)**(-1/gam))**(gam + 1)/(gam + 1)
        dPhi = lambda b: np.where(b > 1.0, -np.maximum(b, 1e-300)**(-1/gam - 2)/gam, 0.0)   # d/db of b^{-(gam+1)/gam}/(gam+1)
    else:
        Phi = lambda b: Gam(gam + 1)*gammainc(gam + 1, np.maximum(b, 1e-300)**(-1/gam))
        dPhi = lambda b: -np.exp(-np.maximum(b, 1e-300)**(-1/gam))*np.maximum(b, 1e-300)**(-(gam + 1)/gam - 1)/gam
    return Phi, dPhi
def run(regime, sig, F):
    Phi, dPhi = make(regime); tau = dl*sig; cq = np.exp(gam**2*sig**2/2); mu = gam*dl*sig**2
    G = lambda x: cq*0.5*erfc((x - mu)/(tau*np.sqrt(2)))
    q = lambda x: cq*np.exp(-(x - mu)**2/(2*tau**2))/np.sqrt(2*np.pi*tau**2)
    dq = lambda x: -(x - mu)/tau**2*q(x)
    hi = np.log(F*cq*Phi(0.0)); s = np.linspace(hi - 4 - 10*tau - 1, hi + 10*tau + 1, 600001); hs = s[1] - s[0]
    def lam(y, u, m):
        B = sum(mj*G(s - uj) for uj, mj in zip(u, m)); E = Phi(B)
        return np.array([F*np.exp(-yy)*np.sum(q(s - yy)*E)*hs for yy in np.atleast_1d(y)])
    res_m = lambda x: brentq(lambda m: lam(x, [x], [m])[0] - 1, 1e-6, 1e8)
    def grad(x, h=1e-4):
        m = res_m(x); return (np.log(lam(x + h, [x], [m])[0]) - np.log(lam(x - h, [x], [m])[0]))/(2*h)
    xs = np.linspace(hi - 4, hi - 0.005, 41); gs = [grad(x) for x in xs]
    i = next(i for i in range(len(xs) - 1) if gs[i]*gs[i + 1] < 0)
    xstar = brentq(grad, xs[i], xs[i + 1], xtol=1e-10); mstar = res_m(xstar)
    S = lambda y, x: np.log(lam(y, [x], [res_m(x)])[0]); d = 0.03*tau
    syy = (S(xstar + d, xstar) - 2*S(xstar, xstar) + S(xstar - d, xstar))/d**2
    sxx = (S(xstar, xstar + d) - 2*S(xstar, xstar) + S(xstar, xstar - d))/d**2
    # formula of Theorem 5 with Phi in place of phi (one species: B' = m q + m' G, m' from the equilibrium condition)
    B = mstar*G(s - xstar); w = dPhi(B); J = np.sum(q(s - xstar)*Phi(B))*hs
    mp = -np.sum(q(s - xstar)*w*mstar*q(s - xstar))/np.sum(q(s - xstar)*w*G(s - xstar))
    form = 2*np.sum(dq(s - xstar)*w*(mstar*q(s - xstar) + mp*G(s - xstar)))*hs/J
    print(f"{regime} sig={sig} F={F}: u*={xstar:.5f}, s_yy={syy:+.4f}, s_xx={sxx:+.4f}, sum={sxx + syy:+.5f}, formula {form:+.5f}")
    assert sxx + syy > 0 and abs(form - (sxx + syy)) < 0.01*abs(form) + 1e-4
    for eps in tau*np.array([0.1, 0.05, 0.02]):
        u = [xstar - eps, xstar + eps]
        sol = fsolve(lambda m: lam(u, u, m) - 1, [mstar/2, mstar/2], xtol=1e-13)
        N = sol*np.exp(np.array(u)); Sm = lambda N: N*lam(u, u, N*np.exp(-np.array(u)))
        Jm = np.zeros((2, 2))
        for j in range(2):
            e = np.zeros(2); e[j] = 1e-6*N[j]; Jm[:, j] = (Sm(N + e) - Sm(N - e))/(2*e[j])
        rad = max(abs(np.linalg.eigvals(Jm))); r = np.max(abs(lam(u, u, sol) - 1))
        assert np.all(sol > 0) and r < 1e-9 and rad < 1, (eps, sol, r, rad)
    print("   pairs x* -+ eps coexist, stable under the generation map, for eps/tau = 0.1, 0.05, 0.02")
for regime, sig, F in [("periodic", 0.4, 12.0), ("random", 0.4, 6.0), ("periodic", 0.2, 30.0), ("random", 0.8, 6.0)]:
    run(regime, sig, F)
print("all checks passed")
