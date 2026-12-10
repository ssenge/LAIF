"""Fixed directions: for any finite set of directions theta_1..theta_M in R^2 there is a density P != N(0, I) whose
projections on every theta_i are exactly N(0, 1): P = G + eps * prod_i d/d(theta_i-perp) psi, psi = N(0, s^2 I),
since the integral of a derivative along each projection line vanishes. Checks on a grid."""
import numpy as np
M, s, eps = 5, 0.6, None
th = np.pi * np.arange(M) / M + 0.1
h = 0.02; x = np.arange(-8, 8, h); X, Y = np.meshgrid(x, x, indexing='ij')
G = np.exp(-(X**2 + Y**2) / 2) / (2 * np.pi)
import sympy as sp
xs, ys = sp.symbols('x y'); fs = sp.exp(-(xs**2 + ys**2) / (2 * s**2)) / (2 * sp.pi * s**2)
for a in th:                                   # exact derivative along theta-perp = (-sin a, cos a)
    fs = -sp.sin(a) * sp.diff(fs, xs) + sp.cos(a) * sp.diff(fs, ys)
f = sp.lambdify((xs, ys), fs, 'numpy')(X, Y)
eps = 0.9 * np.min(G[f < 0] / -f[f < 0])
P = G + eps * f
assert P.min() >= -1e-12 and abs(P.sum() * h * h - 1) < 1e-6
def proj(D, a, t):                              # density of <theta, z> at t, by binning on the grid
    u = X * np.cos(a) + Y * np.sin(a); return np.histogram(u, bins=t, weights=D * h * h)[0] / np.diff(t)
t = np.linspace(-5, 5, 101)
for a in list(th) + [th[0] + np.pi / (2 * M), 0.77]:
    d = np.max(np.abs(proj(P, a, t) - proj(G, a, t)))
    print('direction %.3f  max |proj density diff| %.2e  %s' % (a, d, 'tested' if a in th else 'untested'))
    assert (d < 1e-3) if a in th else (d > 1e-2)   # tested: zero up to binning error of the grid
tv = 0.5 * np.abs(P - G).sum() * h * h
print('eps %.3f  TV(P, G) %.4f' % (eps, tv))
assert tv > 0.01
