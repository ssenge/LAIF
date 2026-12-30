"""Checks for PROOF.md. Support only, no part of a proof.
(1) inequality (A) for random one-mode states; (2) Theorem 3 for random entangled two-mode states;
(3) Theorem 3 for random pure Gaussians, n = 2 and 3; (4) Counterexample 4; (5) the state of
Proposition 9; (6) the convexity step in Corollary 2a. Floating point; needs numpy."""
import numpy as np

rng = np.random.default_rng(1)
LPE = np.log(np.pi * np.e)
TOL = 1e-9


def G(v):
    v = np.minimum(v, 0.5)
    return np.log(v + 1 / (4 * v))


def entropy(r, cell):
    r = r[r > 1e-300]
    return -np.sum(r * np.log(r)) * cell


def power(h, n=1):
    return np.exp(2 * h / n) / (2 * np.pi * np.e)


# Hermite functions on a grid. The density of x cos(t) + p sin(t) is |sum_n c_n e^{-int} H_n|^2.
def hermite(levels, half, points):
    x = np.linspace(-half, half, points)
    H = [np.pi ** -0.25 * np.exp(-x * x / 2)]
    H.append(2 ** 0.5 * x * H[0])
    for n in range(1, levels - 1):
        H.append((2 / (n + 1)) ** 0.5 * x * H[n] - (n / (n + 1)) ** 0.5 * H[n - 1])
    return np.array(H[:levels]), x[1] - x[0]


def quadrature(a, sign):
    """(a x + sign p/a)/sqrt2 = scale * (x cos t + p sin t)"""
    return np.hypot(a, 1 / a) / 2 ** 0.5, np.arctan2(sign / a, a)


# (1) One mode, pure and mixed.
H, dx = hermite(8, 12, 3001)
worst = np.inf
for _ in range(3000):
    c = rng.normal(size=(rng.integers(1, 4), 8)) + 1j * rng.normal(size=8)
    c *= rng.uniform(0.2, 1) ** np.arange(8)
    c /= np.linalg.norm(c)
    h = lambda t: entropy(np.sum(np.abs((c * np.exp(-1j * t * np.arange(8))) @ H) ** 2, 0), dx)
    scale, t = quadrature(np.exp(rng.normal() / 2), rng.choice([-1, 1]))
    worst = min(worst, h(0) + h(np.pi / 2) - LPE - G(power(h(t) + np.log(scale))))
print("(1) inequality (A), 3000 states: smallest excess %.3g" % worst)
assert worst > -TOL

# (2) Two modes, K = diag(a_1, a_2), any signs S.
H, dx = hermite(5, 8, 161)
worst = np.inf
for _ in range(1000):
    c = (rng.normal(size=(5, 5)) + 1j * rng.normal(size=(5, 5)))
    c *= rng.uniform(0.2, 1) ** np.add.outer(np.arange(5), np.arange(5))
    c /= np.linalg.norm(c)

    def h(t):
        ph = np.exp(-1j * np.outer(t, np.arange(5)))
        return entropy(np.abs(H.T @ (ph[0][:, None] * c * ph[1]) @ H) ** 2, dx * dx)
    q = [quadrature(np.exp(rng.normal() / 2), rng.choice([-1, 1])) for _ in range(2)]
    hy = h([q[0][1], q[1][1]]) + np.log(q[0][0] * q[1][0])
    worst = min(worst, h([0, 0]) + h([np.pi / 2] * 2) - 2 * LPE - 2 * G(power(hy, 2)))
print("(2) Theorem 3, 1000 two-mode states: smallest excess %.3g" % worst)
assert worst > -TOL


# (3) Pure Gaussians exp(-x.(M+iL)x/2), y = (Kx + S K^-T p)/sqrt2.
def gaussian(M, L, K, S):
    n, Mi = len(M), np.linalg.inv(M)
    Gxx, Gpp, Gxp = Mi / 2, (M + L @ Mi @ L) / 2, -Mi @ L / 2
    B = S @ np.linalg.inv(K).T
    Gy = (K @ Gxx @ K.T + B @ Gpp @ B.T + K @ Gxp @ B.T + B @ Gxp.T @ K.T) / 2
    hh = n * np.log(2 * np.pi * np.e) + np.linalg.slogdet(Gxx)[1] / 2 + np.linalg.slogdet(Gpp)[1] / 2
    return hh, Gy


worst = np.inf
for _ in range(20000):
    n = rng.integers(2, 4)
    A, L, K = rng.normal(size=(3, n, n))
    hh, Gy = gaussian(A @ A.T + 0.05 * np.eye(n), L + L.T, K, np.diag(rng.choice([-1, 1], n)))
    worst = min(worst, hh - n * LPE - n * G(np.exp(np.linalg.slogdet(Gy)[1] / n)))
print("(3) Theorem 3, 20000 pure Gaussians: smallest excess %.3g" % worst)
assert worst > -TOL
d = 0.1                                       # equality: M = 1/(2A), L = -C/A with A = B
A, C = (d + 1 / (4 * d)) / 2, (d - 1 / (4 * d)) / 2
S = np.diag([1, -1])
hh, Gy = gaussian(np.eye(2) / (2 * A), -C / A * S, np.eye(2), S)
assert abs(hh - 2 * LPE - 2 * G(d)) < TOL and np.allclose(Gy, d * np.eye(2))

# (4) Counterexample 4, r = 1/2: the eigenvalue version fails by ln cosh 2r.
r = 0.5
B = np.array([[np.cosh(r), np.sinh(r)], [np.sinh(r), np.cosh(r)]])
hh, Gy = gaussian(np.linalg.inv(B @ B.T), np.zeros((2, 2)), np.eye(2), S)
gap = hh - 2 * LPE - np.sum(G(np.linalg.eigvalsh(Gy)))
print("(4) Counterexample 4: left minus right = %.6f, -ln cosh 1 = %.6f" % (gap, -np.log(np.cosh(1))))
assert abs(gap + np.log(np.cosh(1))) < TOL
assert abs(hh - 2 * LPE - 2 * G(np.linalg.det(Gy) ** 0.5)) < TOL

# (5) Proposition 9: (x_+, p_-) has the law 0.99 N(0, C0) + 0.01 N(0, 100), C0 = [[.6, -.5], [-.5, .6]].
eta, lam = 0.01, 100.0
z = np.linspace(-120, 120, 240001)
normal = lambda z, v: np.exp(-z * z / (2 * v)) / (2 * np.pi * v) ** 0.5
h = lambda v: entropy((1 - eta) * normal(z, v) + eta * normal(z, lam), z[1] - z[0])
excess, Ny, Nw = 2 * h(0.6) - LPE, power(h(0.1)), power(h(1.1))
u, w = np.meshgrid(np.linspace(-60, 60, 6001), np.linspace(-60, 60, 1201), indexing="ij")
f0, f1 = (1 - eta) * normal(u, 0.1) * normal(w, 1.1), eta * normal(u, lam) * normal(w, lam)
cell = (u[1, 0] - u[0, 0]) * (w[0, 1] - w[0, 0])
Iu = np.sum((f0 * u / 0.1 + f1 * u / lam) ** 2 / (f0 + f1)) * cell
Iw = np.sum((f0 * w / 1.1 + f1 * w / lam) ** 2 / (f0 + f1)) * cell
det1 = ((1 - eta) * 0.1 + eta * lam) * ((1 - eta) * 1.1 + eta * lam)
print("(5) entropy sum - ln(pi e) = %.4f, G(N(y)) = %.4f, N(y) = %.4f, N(y') = %.4f" % (excess, G(Ny), Ny, Nw))
print("    determinants of the two transposed blocks: %.4f, %.4f (both >= 1/4)" % (det1, Iu * Iw / 16))
assert 0 < excess < G(Ny) and det1 >= 0.25 and Iu * Iw / 16 >= 0.25
# (6) Corollary 2a: F is convex along the geometric mean of pure Gaussian covariance matrices.
def power_of(P, s):
    e, V = np.linalg.eigh(P)
    return (V * e ** s) @ V.T


def pure(M, L):
    Mi = np.linalg.inv(M)
    return np.block([[Mi, -Mi @ L], [-L @ Mi, M + L @ Mi @ L]]) / 2


def F(g):
    n = len(g) // 2
    return (np.linalg.slogdet(g[:n, :n])[1] + np.linalg.slogdet(g[n:, n:])[1] - np.linalg.slogdet(g)[1]) / 2


worst = np.inf
for _ in range(3000):
    n, lam = rng.integers(1, 4), rng.random()
    g1, g2 = (pure(A @ A.T + 0.1 * np.eye(n), L + L.T) for A, L in rng.normal(size=(2, 2, n, n)))
    a, b = power_of(g1, 0.5), power_of(g1, -0.5)
    g = a @ power_of(b @ g2 @ b, lam) @ a
    W = np.block([[np.zeros((n, n)), np.eye(n)], [-np.eye(n), np.zeros((n, n))]])
    assert np.allclose(4 * g @ W @ g, W, atol=1e-5)
    assert np.linalg.eigvalsh((1 - lam) * g1 + lam * g2 - g)[0] > -1e-7
    worst = min(worst, (1 - lam) * F(g1) + lam * F(g2) - F(g))
print("(6) Corollary 2a, 3000 pairs, n = 1 to 3: smallest convexity excess %.3g" % worst)
assert worst > -1e-7
print("all checks passed")
