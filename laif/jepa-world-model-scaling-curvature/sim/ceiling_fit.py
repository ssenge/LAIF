"""Checks of the curvature statements and fits of ceiling laws to the published second-order compute laws [1].
[1] arXiv:2610.10515, Table 2: L(C) = E + A C^(alpha - gamma ln C), fit window 2e19..9.5e22 FLOPs."""
import numpy as np
from scipy.optimize import least_squares
rng = np.random.default_rng(1)

# 1. sums of power laws are log-convex in s = ln C: F F'' >= F'^2
for _ in range(2000):
    c, a, s = rng.random(5), rng.normal(0, 2, 5), rng.normal(0, 3)
    w = c * np.exp(-a * s); F, F1, F2 = w.sum(), -(a * w).sum(), (a * a * w).sum()
    assert F * F2 - F1 ** 2 >= -1e-9 * F * F2

# 2. elasticity of g(y) = 1-(1-y)^t is t w^(t-1)/sum_{j<t} w^j (w = 1-y), decreasing in y; overshoot increasing
def el(fun, y, eps=1e-6): return (np.log(fun(y * (1 + eps))) - np.log(fun(y * (1 - eps)))) / (2 * eps)
for t in [2, 3, 9, 30]:
    ys = np.linspace(0.01, 0.99, 99)
    e = np.array([el(lambda y: 1 - (1 - y) ** t, y) for y in ys])
    assert np.allclose(e, t * (1 - ys) ** (t - 1) / np.array([sum((1 - y) ** j for j in range(t)) for y in ys]), atol=1e-5)
    assert np.all(np.diff(e) < 1e-7)  # tiny values near y = 1 for large t
    eo = np.array([el(lambda y: (1 + y) ** t - 1, y) for y in ys])
    assert np.all(np.diff(eo) > -1e-7)

# 3. ceiling laws against the published second-order laws
lc = np.linspace(np.log(2e19), np.log(9.5e22), 200)
pub = {'DROID': (0.218, 7.96e-19, 1.91, 0.02308), 'RoboCasa': (0.1709, 1.66e-17, 1.761, 0.02105)}
forms = {'rollout (1-exp(-x))^2': lambda x: (1 - np.exp(-x)) ** 2, 'logistic x/(1+x)': lambda x: x / (1 + x)}
for k, (E, A, al, g) in pub.items():
    L = E + A * np.exp(lc * (al - g * lc))
    slope = al - 2 * g * lc
    print('%s: log-log slope of L - E from %.2f to %.2f over the window' % (k, slope[0], slope[-1]))
    for nm, phi in forms.items():
        best = None
        for c0 in [44, 46, 48, 50, 52]:
            for a0 in [0.3, 0.6, 1.0]:
                f = lambda p: p[0] + np.exp(p[1]) * phi(np.exp(-p[2] * (lc - p[3]))) - L
                r = least_squares(f, [E, np.log(0.2), a0, c0])
                if best is None or r.cost < best.cost: best = r
        dev = np.abs(best.fun).max()
        print('  %-22s max |dev| %.1e  E %.3f  E+S %.3f  a %.2f  C0 %.1e' % (nm, dev, best.x[0], best.x[0] + np.exp(best.x[1]), best.x[2], np.exp(best.x[3])))
        assert dev < 2.5e-4
print('all checks passed')
