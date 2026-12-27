"""Constants, examples and the Lemma of the page, on small matrices (a few seconds)."""
import numpy as np
from math import asin, pi, sqrt
from scipy.integrate import quad
from scipy.stats import norm
rng = np.random.default_rng(0)

def M(A):
    n = len(A); B = np.kron(A, A); Q = [np.outer(a, b) + np.outer(b, a) for i, a in enumerate(np.eye(n)) for b in np.eye(n)[i:]]
    Q = np.array([(q / np.linalg.norm(q)).ravel() for q in Q]).T
    return np.linalg.eigvalsh(Q.T @ (B + B.T) @ Q / 2).max()
rot = lambda r, th: r * np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])

# Lemma: numerical radius on symmetric tensors of degree 3 and 4 is at most ||A||^(k-2) M; bounds on M
for _ in range(40):
    n = int(rng.integers(2, 4)); A = rng.normal(size=(n, n)); A *= rng.uniform(.3, .99) / np.linalg.norm(A, 2); m = M(A)
    assert max(np.linalg.norm((A + A.T) / 2, 2) ** 2, abs(np.linalg.eigvals(A)).max() ** 2) <= m + 1e-12 <= np.linalg.norm(A, 2) ** 2 + 2e-12
    K = np.kron(A, A)
    for k in (3, 4):
        K = np.kron(K, A)
        assert abs(np.linalg.eigvalsh((K + K.T) / 2)).max() <= np.linalg.norm(A, 2) ** (k - 2) * m + 1e-12
# Theorem 2, examples
for r, th in ((.9, .3), (.9, .5), (.5, 1.2)):
    assert abs(M(rot(r, th)) - r * r) < 1e-12
    print("rotation r %.1f, theta %.1f: smallest |sigma| %.3f, M %.3f" % (r, th, abs(r * np.cos(th)), r * r))
assert abs(M(np.array([[0, .7], [0, 0]])) - .49 / 2) < 1e-12
# Theorem 3(a): the best degree >= 2 score by enumeration, and the two examples
for _ in range(200):
    rho = rng.uniform(0, .99, 3); gam = rng.uniform(0, 1, 3) * (1 - rho ** 2)
    top = max(np.prod(rho ** (2 * np.array(k))) + np.prod(gam ** np.array(k)) for k in np.ndindex(5, 5, 5) if sum(k) >= 2)
    assert abs(top - (rho ** 4 + gam ** 2).max()) < 1e-12
for rho, gam in (((.5, .5), (.7, 0)), ((.9, .7), (0, .5))):
    rho, gam = np.array(rho), np.array(gam)
    print("rho", rho, "gamma", gam, "| without action %.4f against %.4f | with action %.4f against %.4f" % (rho.min(), rho.max() ** 2, (rho ** 2 + gam).min(), (rho ** 4 + gam ** 2).max()))
# Proposition
kappa = quad(lambda t: -t * norm.logsf(t) * norm.pdf(t), -12, 12)[0]; assert abs(kappa - .90320) < 1e-5 and kappa ** 2 / sqrt(2) > .5768
print("kappa %.5f, kappa^2/sqrt 2 %.5f" % (kappa, kappa ** 2 / sqrt(2)))
# Theorem 5: V by polar quadrature of E[sign(XY) E[z2' z2'' | X, Y]]
a0, p, q, s2 = .3, .8, .1, .08; t2 = 1 - p * p; V = 2 / pi * (q * asin(p) + s2 / sqrt(t2))
def f(ph):   # X = R cos ph, Y = R (p cos ph + t sin ph), E R^2 = 2
    x, y = np.cos(ph), p * np.cos(ph) + sqrt(t2) * np.sin(ph)
    return np.sign(x * y) * (q + s2 * p / t2 + 2 * s2 * (y - p * x) * (x - p * y) / t2 ** 2) / (2 * pi)
brk = sorted(b % (2 * pi) for b in (pi / 2, 3 * pi / 2, -asin(p), pi - asin(p))); pts = [0, *brk, 2 * pi]
num = sum(quad(f, a, b)[0] for a, b in zip(pts, pts[1:]))
s = sqrt(s2); ev = np.linalg.eigvalsh(np.eye(2) - np.diag([a0 ** 2, 0]) - np.array([[p, s], [s, q]])); assert ev.min() > 0
assert abs(num - V) < 1e-8 and V > q; print("V %.4f, quadrature %.4f, q %.1f, noise eigenvalues" % (V, num, q), ev.round(4))
