"""Floating-point test of Theorem 7 (SEPARATION.md) on random reversible chains, and of the equality in (a) in the
uniform case. The output shows the largest ratio (left side)/(right side) of each bound; it must be at most 1.
Usage: python separation.py [number of chains] [seed]"""
import sys
import numpy as np

N = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)


def ratios(C, pi):
    """Largest ratios for (a), F(x) <= M + s_x, (b), (c); C is the matrix of conductances."""
    n = len(pi)
    Q = C / pi[:, None]; Q -= np.diag(Q.sum(1))
    r = np.sqrt(pi)
    lam, E = np.linalg.eigh(-(Q * r[:, None] / r[None, :])); lam, phi = lam[1:], E[:, 1:] / r[:, None]
    K = (1 / lam).sum()
    A = np.kron(Q, np.eye(n)) + np.kron(np.eye(n), Q)
    off = [i * n + j for i in range(n) for j in range(n) if i != j]
    m = np.zeros(n * n); m[off] = np.linalg.solve(A[np.ix_(off, off)], -np.ones(len(off))); m = m.reshape(n, n)
    F = m @ pi; M = pi @ F
    t = np.r_[0, np.geomspace(1e-5 / lam[-1], 40 / lam[0], 2000)]
    sep = -np.einsum('xj,zj,jt->xzt', phi, phi, np.exp(-np.outer(lam, t))).min(1)
    s = np.trapezoid(sep, t)
    I = np.trapezoid(sep[:, None] * sep[None], t)
    x, y = np.triu_indices(n, 1)                             # pairs of different states
    return np.array([(m / (I + F.max()))[x, y].max(), (F / (M + s)).max(),
                     (m / (M + s[:, None] + s[None, :] - I))[x, y].max(), m.max() / (K / 2 + 1.5 * s.max())])


worst = np.zeros(4)
for _ in range(N):
    n = int(rng.integers(2, 7))
    spread = rng.uniform(0.3, 2.0)
    pi = np.exp(spread * rng.normal(size=n)); pi /= pi.sum()
    C = np.triu(np.exp(spread * rng.normal(size=(n, n))) * (rng.random((n, n)) < rng.uniform(0.3, 1)), 1)
    for i in range(1, n):                                    # a random tree keeps the chain irreducible
        C[rng.integers(0, i), i] += np.exp(spread * rng.normal())
    worst = np.maximum(worst, ratios(C + C.T, pi))
print(N, "chains; largest ratios: (a) %.5f, F %.5f, (b) %.5f, (c) %.5f" % tuple(worst))
assert worst.max() < 1 + 1e-4                                # the integrals over t are approximate
for n in range(2, 8):                                        # jumps to uniform states: equality in (a)
    assert abs(ratios((1 - np.eye(n)) / n**2, np.ones(n) / n)[0] - 1) < 1e-4
print("equality in (a) for jumps to uniform states; all tests passed")
