"""Tests of Theorems 1 and 4 in floating point: K, the meeting times m, the law nu and the identity of Theorem 4."""
import numpy as np


def data(c, pi):
    n = len(pi)
    Q = c / pi[:, None]
    np.fill_diagonal(Q, 0)
    np.fill_diagonal(Q, -Q.sum(1))
    root = np.sqrt(pi)
    lam, U = np.linalg.eigh(-(root[:, None] * Q / root[None, :]))
    phi = U[:, 1:] / root[:, None]                               # eigenfunctions, orthonormal under pi
    lam = lam[1:]
    pair = np.kron(Q, np.eye(n)) + np.kron(np.eye(n), Q)
    off = [i for i in range(n * n) if i // n != i % n]
    m = np.zeros(n * n)
    m[off] = np.linalg.solve(-pair[np.ix_(off, off)], np.ones(len(off)))
    nu = np.array([pi[z]**2 * (1 + pair[z * n + z] @ m) for z in range(n)])
    return lam, phi, (1 / lam).sum(), m.reshape(n, n), nu


rng = np.random.default_rng(5)
largest, error = 0.0, 0.0
for trial in range(3000):
    n = int(rng.integers(2, 7))
    pi = 10 ** rng.uniform(-2, 2, n)
    pi /= pi.sum()
    c = np.triu(10 ** rng.uniform(-2, 2, (n, n)), 1)
    path = trial % 2 == 0
    if path:
        c *= np.eye(n, k=1)
    c = c + c.T
    lam, phi, K, m, nu = data(c, pi)
    weight = 1 / (lam[:, None] + lam[None, :])                   # integral of exp(-(l_i + l_j) t)
    for x in range(n):
        for y in range(x):
            diff = (phi[x] - phi[y]) * phi                       # p_t(x,z) - p_t(y,z) = sum_j diff[z,j] exp(-l_j t)
            value = 0.5 * sum(nu[z] * diff[z] @ weight @ diff[z] for z in range(n))
            error = max(error, abs(value / m[x, y] - 1))
    if path:
        largest = max(largest, m.max() / K)
        assert m.max() <= K * (1 + 1e-7)
assert error < 1e-6
print("identity of Theorem 4: largest relative error %.1e; largest m/K on birth-death chains %.6f" % (error, largest))
