"""Theorem 3, K = 2: a nonlinear, exactly normal encoder of a damped rotation with C_2 = C_1^2 (series and simulation)."""
import numpy as np
from scipy.special import gammaln
from scipy.optimize import fsolve

B = 0.5740306919405274                        # U = 1 where (3 arg/2pi mod 1) < B, else exp(2 pi i/3)
W = np.exp(2j * np.pi / 3)
J = np.arange(-60, 61); P = 1 + 3 * J; I = np.arange(300)[None]; aP = np.abs(P)[:, None]
# squared Laguerre coefficients of |z| on angular mode P
a = (aP + 1) / 2; x = np.where(aP > a, aP - a, 1.)
rad = np.exp(2 * gammaln(a + 1) + 2 * (gammaln(x + I) - gammaln(x)) - gammaln(I + 1) - gammaln(I + aP + 1))
rad[P == 1] = 0; rad[P == 1, 0] = 1
j = np.where(J == 0, 1, J)
lo = np.where(J == 0, B, (np.exp(-2j * np.pi * j * B) - 1) / (-2j * np.pi * j))
hi = np.where(J == 0, 1 - B, (1 - np.exp(-2j * np.pi * j * B)) / (-2j * np.pi * j))
u2 = np.abs(lo + W * hi)**2
def c(k, r, th): return (u2[:, None] * rad * r**(k * (aP + 2 * I)) * np.exp(1j * k * P * th)[:, None]).sum()
def eq(p): d = c(2, *p) - c(1, *p)**2; return [d.real, d.imag]
r, th = fsolve(eq, [0.7773, 0.3946], xtol=1e-14)
print("r, theta", r, th, " c_1", c(1, r, th), " |c_2 - c_1^2|", abs(c(2, r, th) - c(1, r, th)**2))
assert abs(c(2, r, th) - c(1, r, th)**2) < 1e-12 and abs(r - .77730918) < 1e-5 and abs(th - .39455093) < 1e-5

g = np.random.default_rng(0); N = 4_000_000
def noise(): return (g.standard_normal(N) + 1j * g.standard_normal(N)) / 2**.5
def h(z): return z * np.where((3 * np.angle(z) / (2 * np.pi)) % 1 < B, 1, W)
z = noise(); h0 = h(z); assert abs((abs(h0)**4).mean() - 2) < .01 and abs((h0**2).mean()) < .003
for k in (1, 2):
    z = r * np.exp(1j * th) * z + (1 - r * r)**.5 * noise(); m = (h(z) * h0.conj()).mean()
    print("k", k, "simulated", m, "series", c(k, r, th)); assert abs(m - c(k, r, th)) < .003
