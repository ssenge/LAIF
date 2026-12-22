"""Data for the figure (k = e^-u, gamma = 2, delta = T = 1, sigma = 0.4, F = 4). Asserts: the closed form of s_xx + s_yy
against finite differences, uniqueness of the equilibrium from random starts, and the four-species split.
Usage: figure_data.py <output folder>."""
import sys
import numpy as np
from scipy.special import ndtr, ndtri
from scipy.optimize import brentq, fsolve
out = sys.argv[1] if len(sys.argv) > 1 else "."
gam, F, tau = 2.0, 4.0, 0.4
c, mu = np.exp(gam**2*tau**2/2), gam*tau**2
s = np.linspace(-9, 7, 6401); h = s[1] - s[0]
q = lambda x: c*np.exp(-(x - mu)**2/(2*tau**2))/np.sqrt(2*np.pi)/tau
G = lambda x: c*ndtr(-(x - mu)/tau)
def ll(y, u, m):                                            # log per-capita growth of traits y
    E = np.minimum(1/np.maximum(sum(b*G(s - a) for a, b in zip(u, m)), 1e-300), 1.0)
    return np.array([np.log(F) - v + np.log(np.sum(q(s - v)*E)*h) for v in np.atleast_1d(y)])
def mono(x): return brentq(lambda lm: ll(x, [x], [np.exp(lm)])[0], np.log(1.0001/c), 25)
def S(y, x): return ll(y, [x], [np.exp(mono(x))])
grad = lambda x, e=1e-4: (S(x + e, x)[0] - S(x - e, x)[0])/(2*e)
hi = np.log(F*c); xs = brentq(grad, hi - 3, hi - 0.05, xtol=1e-11)
d = 0.02*tau
fd = (S(xs + d, xs)[0] + S(xs - d, xs)[0] + S(xs, xs + d)[0] + S(xs, xs - d)[0])/d**2
M = np.exp(mono(xs))*c; v0 = -ndtri(1/M); v = np.linspace(-14, v0, 200001); dv = v[1] - v[0]
L = -np.log(ndtr(-v)); tr = lambda f: (f.sum() - (f[0] + f[-1])/2)*dv
A, B, r0, L0 = tr(L), tr((v0 - v)*L), np.exp(-v0**2/2)/np.sqrt(2*np.pi)*M, np.log(M)
D = (2*L0*B - A**2 + r0*A - L0**2)/(L0*(1 + L0))
print(f"x* = {xs:.6f}, M = {M:.5f}, D = {D:.6f}: 2D/tau^2 = {2*D/tau**2:.5f}, finite differences {fd:.5f}")
assert abs(2*D/tau**2/fd - 1) < 3e-3
g = np.linspace(-1.0, 1.0, 61)                              # panel a: mutual invasion region, deviations in units of tau
T = np.array([S(xs + g*tau, xs + b*tau) for b in g])        # T[i, j]: mutant g[j], resident g[i]
mut = (T > 1e-9) & (T.T > 1e-9)                             # above rounding noise, which is all there is on the diagonal
assert not mut.diagonal().any()
with open(out + "/mutual.csv", "w") as f:
    f.write("a b\n" + "".join(f"{g[j]:.2f} {g[i]:.2f}\n" for i in range(61) for j in range(61) if mut[i, j]))
off = [S(xs - e*tau, xs + e*tau)[0] for e in (0.02, 0.05, 0.1)] + [S(xs + e*tau, xs - e*tau)[0] for e in (0.02, 0.05, 0.1)]
assert min(off) > 0
def eq(u, m0): return np.exp(fsolve(lambda lm: ll(u, u, np.exp(lm)), np.log(m0), xtol=1e-13))
def comm(x): return np.array([x, 0.2, -1.0]), eq([x, 0.2, -1.0], [2.5, 1.8, 18.0])
def gr(x, e=1e-4): u, m = comm(x); return (ll(x + e, u, m)[0] - ll(x - e, u, m)[0])/(2*e)
x3 = brentq(gr, 1.18, 1.36, xtol=1e-10); u3, m3 = comm(x3)
rng = np.random.default_rng(0); hits = 0
for _ in range(60):                                         # uniqueness: every converged start gives the same masses
    m, _, ok, _ = fsolve(lambda lm: ll(u3, u3, np.exp(lm)), np.log(m3) + rng.normal(0, 1, 3), xtol=1e-13, full_output=True)
    if ok == 1 and np.max(abs(ll(u3, u3, np.exp(m)))) < 1e-9: hits += 1; assert np.max(abs(np.exp(m)/m3 - 1)) < 1e-6
assert hits >= 20
e = 0.3*tau; u4 = np.array([x3 - e, x3 + e, 0.2, -1.0]); m4 = eq(u4, [m3[0]/2, m3[0]/2, m3[1], m3[2]])
assert np.all(m4 > 0) and np.max(abs(ll(u4, u4, m4))) < 1e-9
y = np.linspace(-1.35, 1.9, 326); l3, l4 = ll(y, u3, m3), ll(y, u4, m4)
np.savetxt(out + "/landscape.csv", np.c_[y, l3, l4], header="y three four", comments="", fmt="%.6f")
print(f"three species x* = {x3:.5f}, masses {m3.round(4)}, {hits} starts agree; split masses {m4.round(4)}")
