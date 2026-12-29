"""Floating-point tests of GENERAL.md on random reversible chains: Theorem 5, Lemmas 1 to 5, 7, 8 and 10, Propositions 6 and 9.
Each entry of the output is the largest value of (left side - right side); it must be <= 0 up to rounding.
Usage: python general.py [number of chains] [seed]"""
import sys
import numpy as np
from scipy.special import erfcx

N = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
worst = {}


def test(name, value):
    worst[name] = max(worst.get(name, -np.inf), float(np.max(value)))


def psi(t, s):
    return (s * s - t) / 2 if t <= s * s else (np.sqrt(t) - s)**2 / 2


def ell(xi):
    j = int(xi * xi) + 1
    return xi * xi / (1 + xi) if xi < 1 else np.prod([(2 * i + 1) / (2 * i) for i in range(1, j)]) - 1


def law_of_R(lam):
    """P(R = k) for k = 0, ..., n-1, from the probability that the two level processes visit (k,l)."""
    n = len(lam) + 1
    visit, law = np.zeros((n, n)), np.zeros(n)
    visit[-1, -1] = 1
    for k in range(n - 1, 0, -1):
        for l in range(n - 1, 0, -1):
            first = lam[k - 1] / (lam[k - 1] + lam[l - 1])
            visit[k - 1, l] += visit[k, l] * first
            visit[k, l - 1] += visit[k, l] * (1 - first)
    law[1:] = visit[0, 1:] + visit[1:, 0]
    return law


done = 0
while done < N:
    n = int(rng.integers(3, 7))
    spread = rng.uniform(0.3, 2.5)
    pi = np.exp(spread * rng.normal(size=n)); pi /= pi.sum()
    C = np.triu(np.exp(spread * rng.normal(size=(n, n))) * (rng.random((n, n)) < rng.uniform(0.3, 1)), 1)
    for i in range(1, n):                                   # a random tree keeps the chain irreducible
        C[rng.integers(0, i), i] += np.exp(spread * rng.normal())
    C = C + C.T
    Q = C / pi[:, None]; Q -= np.diag(Q.sum(1))
    r = np.sqrt(pi)
    lam, E = np.linalg.eigh(-(Q * r[:, None] / r[None, :])); lam = lam[1:]
    if lam[-1] > 1e5 * lam[0]:                              # avoid loss of accuracy
        continue
    done += 1
    K = (1 / lam).sum(); Q = Q * K; lam = lam * K; phi = E[:, 1:] / r[:, None]     # time scale K = 1
    A = np.kron(Q, np.eye(n)) + np.kron(np.eye(n), Q)
    off = [i * n + j for i in range(n) for j in range(n) if i != j]
    m = np.zeros(n * n); m[off] = np.linalg.solve(A[np.ix_(off, off)], -np.ones(len(off)))
    nu = pi**2 * (1 + (A @ m).reshape(n, n).diagonal()); m = m.reshape(n, n)
    F = m @ pi; M = pi @ F; s = np.sqrt(max(0.0, 1 - 2 * M)); t = np.r_[0, np.cumsum(1 / lam)]; th = t[1]
    test('Theorem 5', m.max() - 1.495)
    test('m - K', m.max() - 1)

    # Section 1 and 2: Lemma 1 for a random A, level laws (rows are x), Lemma 2
    a = rng.exponential(size=n); a -= a.min(); a /= pi @ np.maximum(-Q @ a, 0)
    test('Lemma 1', pi @ a - nu @ a - s * np.sqrt(pi @ a))
    mu, d = [None] * n, np.ones(n)                          # computed in the eigenbasis, for accuracy
    for k in range(n - 1, -1, -1):
        mu[k] = (E * d) @ E.T * r[None, :] / r[:, None]
        if k:
            d = d * (1 - np.r_[0, lam] / lam[k - 1])
    test('level laws', max(-min(v.min() for v in mu), abs(mu[0] - pi).max()))
    h = [v @ F for v in mu]
    for k in range(1, n):
        test('Lemma 2', h[k] - M - min(t[k], s * np.sqrt(t[k])))

    # Section 3, with integrals over t by the trapezoidal rule
    time = np.r_[0, np.geomspace(1e-5 / lam[-1], 40 * th, 500)]
    p = 1 + np.einsum('xj,zj,jt->xzt', phi, phi, np.exp(-np.outer(lam, time)))
    L = 1 + np.exp(1.5 * rng.normal())
    rt = np.einsum('z,xzt->xt', pi, np.maximum(p - L, 0))
    eta = (s / 2 + np.sqrt(s * s / 4 + (M + 2 * s) / (4 * (L - 1))))**2
    test('r_t monotone', np.diff(rt))
    test('Lemma 3', np.trapezoid(rt, time) - eta)
    X = np.minimum(p, L); c = 1 - rt
    var = np.maximum(np.einsum('z,xzt->xt', pi, X * X) - c * c, 0)
    test('Lemma 4', np.trapezoid(var, time) - th * (L - 0.5))
    x, y, i = rng.integers(0, n), rng.integers(0, n), rng.integers(0, 400)
    v1, v2 = var[x, i], var[y, i]
    test('Lemma 5', (pi * X[x, :, i]) @ m @ (pi * X[y, :, i]) - c[x, i] * c[y, i] * M
         - s * np.sqrt(th * (v1 + v2 + v1 * v2 / 2) / 2) - th * np.sqrt(v1 * v2) / 2)
    S = eta * (1 + np.exp(rng.normal())); om = th * (L - 0.5) / S
    test('Proposition 6', m.max() - M - (S / 2 + s * np.sqrt(th * (om + om * om / 4)) + th * om / 2) / (1 - eta / S)**2)

    # Sections 4 to 6
    gain1 = 0.5 + th - mu[1] @ m @ mu[1].T
    test('Lemma 7', psi(th, s) - gain1)
    test('Proposition 9', 0.07 * th - gain1)
    law, xi = law_of_R(lam), np.sqrt((lam[1:]**-2.0).sum()) / th
    tau, q = law @ t, erfcx(xi)
    test('Lemma 8', max(q - law[1], tau - th * np.sqrt(4 * (1 + xi * xi) / np.pi), th * (1 + ell(xi)) - tau))
    g, beta = max(psi(th, s), 0.07 * th), (tau - q * th) / (1 - q)
    mean = law[1] * g + sum(law[k] * psi(t[k], s) for k in range(2, n))
    test('Lemma 10', max(q * g + (1 - q) * psi(beta, s), psi(tau, s)) - mean)
    test('(8)', m + mean - 1.5)

print(N, "chains")
for name, value in worst.items():
    print(f"  {name:14s} {value:.2g}")
assert max(worst.values()) < 1e-6
print("all tests passed")
