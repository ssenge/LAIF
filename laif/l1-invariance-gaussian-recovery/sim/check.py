"""Checks for Theorems 2, 4(b), 5(c) and Proposition 3."""
import numpy as np
from scipy.special import hyp1f1, gamma, ndtr, ndtri
g = np.random.default_rng(3)

# Theorem 2, m = n = 1: exchange of two adjacent intervals of equal mass; change of the loss by quadrature against 2 rho d^2 kappa F''(v)
def F(d, s, r): return s**r * 2**(r / 2) * gamma((1 + r) / 2) / np.pi**.5 * hyp1f1(-r / 2, .5, -d * d / (2 * s * s))
def change(p, d, rho, r, N=400):
    s = (1 - rho**2)**.5; a, b = ndtr(-p - d), ndtr(-p); k = b - a; m = (np.arange(N) + .5) / N
    I, J = -ndtri(b - k * m), -ndtri(a - k * m); z, S = np.r_[I, J], np.r_[J, I]; w = k / N
    x, y = np.meshgrid(z, z); X, Y = np.meshgrid(S, S); q = np.exp(-(y - rho * x)**2 / (2 * s * s) + y * y / 2) / s
    A = lambda u: np.abs(u)**r
    c = 2 * w * (F(S - rho * z, s, r) - F(z - rho * z, s, r)).sum() + w * w * (q * (A(X - Y) - A(X - y) - A(x - Y) + A(x - y))).sum()
    v = (1 - rho) * p; e = 1e-3
    return c / (2 * rho * d * d * k), (F(v + e, s, r) - 2 * F(v, s, r) + F(v - e, s, r)) / e**2
for rho, r, p in ((.5, .5, 4), (.2, .5, 3), (.5, .25, 4), (.5, 1., 4)):
    c, f = change(p, .01, rho, r); print(f"Theorem 2: rho {rho} r {r}: change {c:.4f}, predicted {f:.4f}")
    assert abs(c - f) < .1 * abs(f) and (c < 0) == (r < 1)

# Theorem 5(c), m = n = 2: derivative of the loss along the flow of V, simulated, against 2(rho_2 - rho_1) E[s Psi_12]
n = 2_000_000; R = np.array([[.9], [.5]]); eta = .1
z = g.standard_normal((2, n)); y = R * z + (1 - R**2)**.5 * g.standard_normal((2, n))
def V(p):
    a, b = p; e = np.exp(-eta * (a * a + b * b)); s = a * b * e
    return np.array([a * e - 2 * eta * b * s - b * s, -(b * e - 2 * eta * a * s) + a * s])
def flow(p, t, k=6):
    h = t / k
    for _ in range(k): a = V(p); b = V(p + h / 2 * a); c = V(p + h / 2 * b); d = V(p + h * c); p = p + h / 6 * (a + 2 * b + 2 * c + d)
    return p
D = [np.linalg.norm(flow(y, t) - flow(z, t), axis=0) for t in (.05, -.05)]; v = y - z
for r in (1., 2., 3.):
    d = (D[0]**r - D[1]**r) / .1; lhs, se = d.mean(), d.std() / n**.5
    q = 2 * (.5 - .9) * z[0] * z[1] * np.exp(-eta * (z**2).sum(0)) * r * (r - 2) * np.linalg.norm(v, axis=0)**(r - 4) * v[0] * v[1]
    rhs, se2 = q.mean(), q.std() / n**.5; print(f"Theorem 5(c): r {r}: simulated {lhs:.4f} +- {se:.4f}, formula {rhs:.4f} +- {se2:.4f}")
    assert abs(lhs - rhs) < 4 * (se**2 + se2**2)**.5 + 1e-3 and (r == 2 or abs(rhs) > 5 * se2)

# Theorem 4(b), n = 2: excess of the family h_a for L1 against the squared error, same samples
rho = .5; y = rho * z + (1 - rho**2)**.5 * g.standard_normal((2, n))
def f0(p, a): return np.where(np.abs(p[1]) < 1 / (2 * a), p[0] / (1 - a * p[1]), p[0])
for a in (.3, .2):
    tab = np.sort(f0(g.standard_normal((2, 4_000_000)), a)); u = (np.arange(len(tab)) + .5) / len(tab)
    h = lambda p: ndtri(np.interp(f0(p, a), tab, u))
    dl, dh = np.abs(y[0] - z[0]), np.abs(h(y) - h(z)); e1, e2 = (dh - dl), (dh**2 - dl**2)
    E = [(x.mean() / m, x.std() / n**.5 / m) for x, m in ((e1, dl.mean()), (e2, (dl**2).mean()))]
    print(f"Theorem 4(b): a {a}: relative excess L1 {E[0][0]:.5f} +- {E[0][1]:.5f}, squared {E[1][0]:.5f} +- {E[1][1]:.5f}")
    assert E[0][0] < .5 * E[1][0] and E[0][0] > -4 * E[0][1]

# Proposition 3, m = 1, n = 2: strips, ratio to the linear encoder
last = 1
for rho in (.9, .99, .999):
    y = rho * z + (1 - rho**2)**.5 * g.standard_normal((2, n)); out = []
    for r in (.5, 1.):
        out.append(min((np.abs(ndtri((np.floor(N * ndtr(y[0])) + ndtr(y[1])) / N) - ndtri((np.floor(N * ndtr(z[0])) + ndtr(z[1])) / N))**r).mean()
                       for N in (3, 5, 10, 20)) / (np.abs(y[0] - z[0])**r).mean())
    print(f"Proposition 3: rho {rho}: ratio for r = 1/2 {out[0]:.3f}, for r = 1 {out[1]:.3f}")
    assert out[0] < last and out[1] > 1; last = out[0]
