"""Checks for PROOF.md. Support only, no part of a proof. Floating point; needs numpy and scipy.
(1) two explicit states: delta, m, D and m/D; (2) the local constant 4 + 6 cos(th) - 2|cos(3 th)|;
(3) inequality (4) with mismatched v, y*; (4) the two lower bounds for T in Lemma 3, matched case;
(5) the gap of Section 4 and u^2 G'' >= 1; (6) the overlap formula of Section 2; (7) Corollary 3.
Frame of Section 2: c = Fock coefficients, x = sqrt(2s) X_{th/2}, p = -sqrt(2s) X_{-th/2}, sin(th) = 1/(2s)."""
import time
import numpy as np
from scipy.optimize import minimize

start = time.time()
rng = np.random.default_rng(1)
LPE = np.log(np.pi * np.e)
N = 40
n = np.arange(N)
x = np.linspace(-16, 16, 3201)
dx = x[1] - x[0]
H = np.zeros((N, x.size))
H[0] = np.pi ** -0.25 * np.exp(-x * x / 2)
H[1] = 2 ** 0.5 * x * H[0]
for k in range(1, N - 1):
    H[k + 1] = (2 / (k + 1)) ** 0.5 * x * H[k] - (k / (k + 1)) ** 0.5 * H[k - 1]
LOGG = -x * x - 0.5 * np.log(np.pi)
a = np.diag(n[1:] ** 0.5, 1)
X, P = (a + a.T) / 2 ** 0.5, (a - a.T) / (2 ** 0.5 * 1j)


def unit(c):
    return np.asarray(c, complex) / np.linalg.norm(c)


def random_state(k):
    return unit((rng.normal(size=k) + 1j * rng.normal(size=k)) * rng.random() ** np.arange(k))


def G(v):
    v = np.minimum(v, 0.5)
    return np.log(v + 1 / (4 * v))


def density(c, angle):
    return np.abs((c * np.exp(-1j * n[:len(c)] * angle)) @ H[:len(c)]) ** 2


def xlog(r, offset=0.0):
    return np.sum(r * (np.log(np.maximum(r, 1e-290)) - offset)) * dx


def direction(angle):
    return np.array([np.cos(angle), np.sin(angle)])


def second_moment(c, u, mean=False):
    """<(u0 X + u1 P)^2>, or the mean <u0 X + u1 P>; two extra levels make the products exact"""
    k = len(c) + 2
    c = np.r_[c, 0, 0]
    w = (u[0] * X[:k, :k] + u[1] * P[:k, :k]) @ c
    return (c.conj() @ w).real if mean else np.linalg.norm(w) ** 2


def variance(c, u):
    return second_moment(c, u) - second_moment(c, u, True) ** 2


def m_and_delta(c, th):
    s = 1 / (2 * np.sin(th))
    h = -xlog(density(c, th / 2)) - xlog(density(c, -th / 2)) + np.log(2 * s)
    u1, u2 = direction(th / 2), direction(-th / 2)
    v1, v2 = variance(c, u1), variance(c, u2)
    cov = (variance(c, u1 + u2) - v1 - v2) / 2
    d = 2 * s * ((v1 * v2) ** 0.5 - abs(cov))
    return h - LPE - G(d), d


def overlap(q, f, tilt=True):
    A = np.exp(q[0])
    g = (A / np.pi) ** 0.25 * np.exp(-(A + 1j * tilt * q[1]) * (x - q[2]) ** 2 / 2 + 1j * q[3] * x)
    return abs(np.sum(g.conj() * f) * dx) ** 2


def polish(f, starts, tilt=True):
    return 1 - max(-minimize(lambda q: -overlap(q, f, tilt), q, method="BFGS").fun for q in starts)


def distance(c):
    """D: grid over all four parameters of the Gaussian (momentum by FFT), then polish the best 20."""
    f = (c @ H[:len(c)])[::16]
    y, h = x[::16], 16 * dx
    size = 512
    mom = 2 * np.pi * np.fft.fftfreq(size, h)
    found = []
    shifts = np.arange(-6, 6.01, 0.3)
    for r in np.arange(0, 2.41, 0.15):
        for t in np.linspace(0, 2 * np.pi, 24, endpoint=False) if r else [0]:
            z = np.tanh(r) * np.exp(1j * t)
            z = (1 - z) / (1 + z)
            g = (z.real / np.pi) ** 0.25 * np.exp(-z.conjugate() * (y - shifts[:, None]) ** 2 / 2)
            o = np.abs(np.fft.fft(g * f, size, axis=1) * h) ** 2
            i, j = np.unravel_index(o.argmax(), o.shape)
            found.append((o[i, j], [np.log(z.real), z.imag, shifts[i], mom[j]]))
    found.sort(key=lambda t: -t[0])
    return polish(c @ H[:len(c)], [q for _, q in found[:20]])


# (1) Explicit states.
re = [0.26203791959368006, 1.7397134709459974, 0.02695892021894177, -0.07343316847836621,
      -0.02982739987874796, -0.09974776500013224, -0.1211297864021664]
im = [0.03182012072160219, 1.4065326859969791, -0.20364481742892832, -0.17757480446124155,
      0.05747386942280558, -0.00421165941556763, -0.03527322443770794]
STATES = [
    ("all delta  ", 1.3350939, [0.54218 + 0.19842j, -0.08959 - 0.00903j, -0.3409 - 0.23265j,
                                -0.41171 - 0.37891j, -0.34332 - 0.23932j], 1.667, 0.502, 1.003),
    ("delta < 1/2", np.pi / 2 / (1 + 1.5409411776457844 ** 2), np.array(re) + 1j * np.array(im), 0.402, 0.470, 2.593),
]
for name, th, c, d0, D0, ratio in STATES:
    c = unit(c)
    m, d = m_and_delta(c, th)
    D = distance(c)
    print("(1) %s: delta %.4f  m %.5f  D %.5f  m/D %.4f" % (name, d, m, D, m / D))
    assert abs(d - d0) < 1e-3 and abs(D - D0) < 1e-3 and abs(m / D - ratio) < 1e-3

# (2) sqrt(1-w)|0> + sqrt(w) e^{i phase}|3>, best phase; D = w for small w.
for th in (np.pi / 2, 1.2, 0.6, 0.05):
    w = 1e-4
    got = min(m_and_delta(np.array([(1 - w) ** 0.5, 0, 0, w ** 0.5 * np.exp(1j * t)]), th)[0] / w
              for t in np.linspace(0, np.pi, 25))
    limit = 4 + 6 * np.cos(th) - 2 * abs(np.cos(3 * th))
    print("(2) th %.2f: m/w %.3f, limit for w -> 0 %.3f" % (th, got, limit))
    assert abs(got - limit) < 0.01

# (3) Inequality (4): <Q> + e - R_1 - R_2 >= 0.
worst = np.inf
for _ in range(1500):
    th = rng.choice([np.pi / 2, 1.2, 0.5, 0.05, 0.005])
    s = 1 / (2 * np.sin(th))
    d = s * (1 - np.cos(th))
    v = 0.5 * 10 ** -rng.uniform(0, 3)
    q = (1 - 4 * v * v) / (v * (1 + 4 * v * v))
    A = np.exp(rng.normal() * rng.choice([0, 0.1, 1]))
    c = random_state(14)
    u1, u2 = direction(th / 2), direction(-th / 2)
    y = s ** 0.5 * (A * u1 + rng.choice([-1, 1]) * u2 / A)
    da = y @ y / 2
    Q = second_moment(c, u1) + second_moment(c, u2) - 1 + q * (second_moment(c, y) - da)
    e = G(d) - G(v) + q * (d - v) + q * (da - d)
    worst = min(worst, Q + e - xlog(density(c, th / 2), LOGG) - xlog(density(c, -th / 2), LOGG))
print("(3) inequality (4), 1500 cases: smallest slack %.4f" % worst)
assert worst > -1e-8

# (4) Lemma 3 with Q = 2 kappa n, e = 0.
slack, factor = np.inf, np.inf
for _ in range(1500):
    th = rng.choice([np.pi / 2, 1, 0.3, 0.02])
    M = rng.integers(1, 20)
    L = rng.uniform(0, 14) * np.log(10)
    c = np.zeros(N, complex)
    if rng.random() < 0.5:
        c[M:] = random_state(N - M)
    else:
        al = rng.uniform(0, 3) * np.exp(1j * rng.choice([0, th / 2, rng.uniform(0, 6)]))
        c[M:] = (al ** n / np.sqrt(np.cumprod(np.maximum(n, 1).astype(float))))[M:] + 1e-9
    c = unit(c)
    S = mu = 0
    for angle in (th / 2, -th / 2):
        r = density(c, angle)
        V = np.maximum(np.log(np.maximum(r, 1e-290)) - LOGG - L, 0) * (r > 1e-25)
        S += np.sum(r * V) * dx
        mu += np.sum(r * (V > 0)) * dx
    T = 2 * (1 + np.cos(th)) * np.sum(n * abs(c) ** 2) - S + 2 * np.log(2)
    slack = min(slack, T - L * mu)
    factor = min(factor, T / min(M / 9, L / 400))
print("(4) Lemma 3, 1500 cases: smallest T - Lambda(mu_1+mu_2) %.2f, smallest T/min(M/9, Lambda/400) %.0f" % (slack, factor))
assert slack > 0 and factor > 1

# (5) Gap and convexity.
th = np.linspace(1e-4, np.pi / 2, 20001)
gap = min((2 * (1 + np.cos(th)) * k - 2 * (1 + abs(np.cos(k * th)))).min() for k in range(3, 41))
u = np.linspace(1e-3, 0.5, 9999)
tau = -(1 - 4 * u * u) / (1 + 4 * u * u)
conv = 1 - tau ** 2 - tau
numeric = np.gradient(np.gradient(G(u), u), u) * u * u
print("(5) smallest gap for 3 <= n <= 40: %.6f; smallest u^2 G'': %.6f" % (gap, conv.min()))
assert gap > 4 - 1e-6 and conv.min() > 1 - 1e-12 and abs(conv - numeric)[500:-5].max() < 1e-3

# (6) |<0|g>|^2 = det(Gamma+1/2)^(-1/2) exp(-u^T (Gamma+1/2)^(-1) u/2).
error = 0
for _ in range(200):
    q = rng.normal(size=4)
    A, b = np.exp(q[0]), q[1]
    Gam = np.array([[1, -b], [-b, A * A + b * b]]) / (2 * A) + np.eye(2) / 2
    exact = np.linalg.det(Gam) ** -0.5 * np.exp(-q[2:] @ np.linalg.solve(Gam, q[2:]) / 2)
    error = max(error, abs(overlap(q, H[0]) - exact))
print("(6) overlap formula, 200 Gaussians: largest error %.1e" % error)
assert error < 1e-9

# (7) Corollary 3: m_0/D_0 for random states, x and p at angles +-45 degrees.
worst = np.inf
for _ in range(150):
    c = random_state(7)
    m, d = m_and_delta(c, np.pi / 2)
    f = (c * np.exp(-1j * n[:7] * np.pi / 4)) @ H[:7]
    D_0 = polish(f, [[0, 0, 0, 0], [0.5, 0, 1, 0], [-0.5, 0, -1, 0], [0, 0, 0, 1], [0, 0, 0, -1]], tilt=False)
    if D_0 > 1e-6:  # below this the ratio is rounding error
        worst = min(worst, (m + G(d)) / D_0)
print("(7) m_0/D_0, 150 random states: smallest %.2f" % worst)
assert worst > 0

print("all checks passed, %.0f s" % (time.time() - start))
