"""Arbitrarily similar coexisting pairs at the monomorphic singular strategy (lognormal omega, k = e^{-u}, u = log r)."""
import numpy as np, sys
from scipy.special import erfc
from scipy.optimize import brentq, fsolve
gam, dl, T, F = 2.0, 1.0, 1.0, float(sys.argv[2]) if len(sys.argv) > 2 else 4.0
sig = float(sys.argv[1]); law = sys.argv[3] if len(sys.argv) > 3 else "lognormal"
if law == "gamma":       # omega ~ Gamma(shape theta, mean 1), theta = 1/sig^2 (so Var log omega ~ sig^2)
    from scipy.special import gammaincc, gammaln
    th = 1/sig**2; tau = dl*sig; cq = np.exp(gammaln(th + gam) - gammaln(th) - gam*np.log(th))
else:
    tau = dl*sig; cq = np.exp(gam**2*sig**2/2); mu = gam*dl*sig**2
hi = np.log(F*cq*T**gam); s = np.linspace(hi - 4 - 10*tau - 1, hi + 10*tau + 1, 600001); hs = s[1] - s[0]
if law == "gamma":
    G = lambda x: cq*gammaincc(th + gam, th*np.exp(np.minimum(x/dl, 50)))
    q = lambda x: np.exp(th*np.log(th) - gammaln(th) + (th + gam)*x/dl - th*np.exp(np.minimum(x/dl, 50)))/dl
else:
    G = lambda x: cq*0.5*erfc((x - mu)/(tau*np.sqrt(2)))
    q = lambda x: cq*np.exp(-(x - mu)**2/(2*tau**2))/np.sqrt(2*np.pi*tau**2)
def lam(y, u, m):                       # per-capita growth of trait y in community (u_j, m_j = N_j k_j)
    B = sum(mj*G(s - uj) for uj, mj in zip(u, m)); E = np.minimum(1/np.maximum(B, 1e-300), T**gam)
    return np.array([F*np.exp(-yy)*np.sum(q(s - yy)*E)*hs for yy in np.atleast_1d(y)])
def res_m(x): return brentq(lambda m: lam(x, [x], [m])[0] - 1, 1e-6, 1e8)
def grad(x, h=1e-4):
    m = res_m(x); return (np.log(lam(x + h, [x], [m])[0]) - np.log(lam(x - h, [x], [m])[0]))/(2*h)
xs = np.linspace(hi - 4, hi - 0.005, 41); gs = [grad(x) for x in xs]
i = next(i for i in range(len(xs) - 1) if gs[i]*gs[i + 1] < 0)
xstar = brentq(grad, xs[i], xs[i + 1], xtol=1e-10); mstar = res_m(xstar)
d = 0.03*tau
S = lambda y, x: np.log(lam(y, [x], [res_m(x)])[0])
syy = (S(xstar + d, xstar) - 2*S(xstar, xstar) + S(xstar - d, xstar))/d**2
sxx = (S(xstar, xstar + d) - 2*S(xstar, xstar) + S(xstar, xstar - d))/d**2
print(f"{law} sig={sig} F={F}: singular u*={xstar:.6f}, m*={mstar:.4f}, M'={mstar*cq*T**gam:.6f}, s_yy={syy:+.4f}, s_xx={sxx:+.4f}, sum={syy+sxx:+.6f}")
assert syy + sxx > 0
for eps in tau*np.array([0.1, 0.05, 0.02, 0.01]):
    u = [xstar - eps, xstar + eps]
    sol = fsolve(lambda m: lam(u, u, m) - 1, [mstar/2, mstar/2], xtol=1e-13)
    N = sol*np.exp(np.array(u)); Sm = lambda N: N*lam(u, u, N*np.exp(-np.array(u)))
    Jm = np.zeros((2, 2))
    for j in range(2):
        e = np.zeros(2); e[j] = 1e-6*N[j]; Jm[:, j] = (Sm(N + e) - Sm(N - e))/(2*e[j])
    rad = max(abs(np.linalg.eigvals(Jm))); res = np.max(abs(lam(u, u, sol) - 1))
    print(f"eps={eps}: masses {sol.round(5)}, residual {res:.1e}, spectral radius {rad:.5f}")
    assert np.all(sol > 0) and res < 1e-9 and rad < 1
print("pairs coexist stably")
