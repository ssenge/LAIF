"""Tests of GENERAL.md on random reversible chains: both bounds of Theorem 5, Lemma 1, the formula for a_(1,1), Proposition 2.
Usage: python general.py [number of chains] [seed]"""
import sys
import numpy as np

N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
worst = dict(m=0.0, thm5=-9.0, lemma1=-9.0, a11=0.0, Gamma=9.0)
for _ in range(N):
    n = int(rng.integers(3, 7))
    spread = rng.uniform(0.3, 2.0)
    pi = np.exp(spread * rng.normal(size=n)); pi /= pi.sum()
    C = np.triu(np.exp(spread * rng.normal(size=(n, n))) * (rng.random((n, n)) < rng.uniform(0.3, 1)), 1)
    for i in range(1, n):                       # a random tree keeps the chain irreducible
        C[rng.integers(0, i), i] += np.exp(spread * rng.normal())
    C = C + C.T
    Q = C / pi[:, None]; Q -= np.diag(Q.sum(1))
    r = np.sqrt(pi)
    lam, E = np.linalg.eigh(-(Q * r[:, None] / r[None, :])); lam = lam[1:]
    K = (1 / lam).sum(); Q = Q * K; lam = lam * K     # time scale K = 1
    A = np.kron(Q, np.eye(n)) + np.kron(np.eye(n), Q)
    off = [i * n + j for i in range(n) for j in range(n) if i != j]
    m = np.zeros(n * n); m[off] = np.linalg.solve(A[np.ix_(off, off)], -np.ones(len(off)))
    nu = pi**2 * (1 + (A @ m).reshape(n, n).diagonal()); m = m.reshape(n, n)
    F = m @ pi; M = pi @ F; s = np.sqrt(max(0.0, 1 - 2 * M)); t = np.cumsum(1 / lam)
    assert nu.min() > -1e-9 and abs(nu.sum() - 1) < 1e-7
    worst['m'] = max(worst['m'], m.max())
    worst['thm5'] = max(worst['thm5'], m.max() - min(1 - s * s + 4 * s, 1.5 - s**3 / 351))
    mu, d = {}, np.ones(n); full = np.r_[0.0, lam]
    for k in range(n - 1, -1, -1):              # rows are the laws mu_k^x, computed in the eigenbasis
        mu[k] = (E * d) @ E.T * r[None, :] / r[:, None]
        if k: d = d * (1 - full / lam[k - 1])
    for k in range(n):
        worst['lemma1'] = max(worst['lemma1'], (mu[k] @ F).max() - M - s * np.sqrt(t[k - 1] if k else 0))
    h = mu[1] @ F; rho = mu[1] / pi
    a11 = t[0] / 2 + (h[:, None] + h[None, :]) / 2 - t[0] / 2 * (rho * nu) @ rho.T
    worst['a11'] = max(worst['a11'], abs(a11 - mu[1] @ m @ mu[1].T).max())
    phi = E[:, 1] / r
    for c in (-1 / phi.max(), -1 / phi.min()):  # the two extreme values of c
        q = 1 + c * phi
        worst['Gamma'] = min(worst['Gamma'], s * s / t[0] + 1 - 2 * (1 - nu @ q) + nu @ q**2)
print(N, "chains;", ", ".join(f"{k}: {v:.3g}" for k, v in worst.items()))
assert worst['thm5'] < 0 and worst['lemma1'] < 1e-7 and worst['a11'] < 1e-6 and worst['Gamma'] > 1 / 27
print("all tests passed")
