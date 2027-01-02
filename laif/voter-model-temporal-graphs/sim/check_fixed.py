"""Exact (linear algebra, all subsets) checks of the lemmas of proofs/PROOFS_FIXED_SEQUENCES.md on small graphs."""
import itertools, numpy as np
rng = np.random.default_rng(475)
EPS = 1e-8

def phi_of(c):                      # c symmetric, zero diagonal, total sum 1
    n = len(c); pi = c.sum(1); best = 9
    for b in range(1, 2**n - 1):
        s = np.array([(b >> i) & 1 for i in range(n)], bool)
        if pi[s].sum() <= .5 + 1e-12: best = min(best, c[s][:, ~s].sum() / pi[s].sum())
    return best

def green(c):                       # G(x,y), density w.r.t. pi, pi-mean 0
    n = len(c); pi = c.sum(1); L = np.diag(pi) - c
    return np.linalg.inv(L + np.outer(pi, pi)) - 1

def connected(c):
    return np.linalg.matrix_power((c > 0) + np.eye(len(c)), len(c)).min() > 0

def graphs(count):
    while count:
        n = rng.integers(4, 9); kind = rng.integers(3)
        a = np.triu(rng.random((n, n)) < rng.uniform(.3, .9), 1).astype(float)
        if kind == 1: a *= 10 ** rng.uniform(-3, 0, (n, n))          # weighted
        if kind == 2:                                               # clique with a tail
            a[:] = 0; k = n // 2 + 1; a[:k, :k] = np.triu(np.ones((k, k)), 1)
            for i in range(k - 1, n - 1): a[i, i + 1] = 1
        a = a + a.T
        if a.sum() and connected(a): count -= 1; yield a / a.sum()

worst = dict(flow=0, K=0, meet=0, beta=0, tv=0, occ=0)
for c in graphs(150):
    n = len(c); pi = c.sum(1); phi = phi_of(c); G = green(c); T = np.diag(G); K = pi @ T
    R = T[:, None] + T[None, :] - 2 * G
    lam = np.sort(np.linalg.eigvalsh(c / np.sqrt(np.outer(pi, pi))))[::-1]
    assert abs(K - sum(1 / (1 - lam[1:]))) < 1e-6 * K
    assert abs((c * R).sum() / 2 - (n - 1)) < 1e-6                   # Foster
    assert all(R[x, y] <= R[x, z] + R[z, y] + 1e-6 for x in range(n) for y in range(n) for z in range(n))
    assert K <= 68 * n / phi * np.log(68 / phi)
    worst['K'] = max(worst['K'], K * phi / n)
    L = np.diag(pi) - c
    for b in range(1, 2**n - 1):                                    # Lemma 1 and Lemma 2, every R
        r = np.array([(b >> i) & 1 for i in range(n)], bool)
        if pi[r].sum() < .5: continue
        u = ~r; g = np.linalg.inv(L[np.ix_(u, u)]); d = np.diag(g)
        q = pi[u] @ d * phi / u.sum(); assert q <= 1 + EPS; worst['flow'] = max(worst['flow'], q)
        assert (T[u] <= d + T[r].max() + 1e-6 * (1 + T.max())).all()
    P = (np.eye(n) + c / pi[:, None]) / 2; KL = 2 * K; trel = 2 / (1 - lam[1]); TL = 2 * T
    assert trel <= 4 / phi**2 + EPS and trel <= KL + EPS
    S = np.sqrt(pi)[:, None] * P / np.sqrt(pi)[None, :]
    for z in range(n):                                              # killed eigenvalue
        D = np.ones(n); D[z] = 0; beta = np.linalg.eigvalsh(D[:, None] * S * D)[-1]
        q = 1 / (1 - beta) / (TL[z] + trel); assert q <= 1 + 1e-6; worst['beta'] = max(worst['beta'], q)
    PP = np.kron(P, P); off = [i * n + j for i in range(n) for j in range(n) if i != j]
    h = np.linalg.solve(np.eye(len(off)) - PP[np.ix_(off, off)], np.ones(len(off)))
    q = np.kron(pi, pi)[off] @ h / (2 * KL); assert q <= 1 + 1e-6; worst['meet'] = max(worst['meet'], q)
    Q = np.eye(n)
    for t in range(1, 60):                                          # mixing
        Q = Q @ P; tv = .5 * abs(Q - pi).sum(1).max(); assert tv <= KL / t + EPS; worst['tv'] = max(worst['tv'], tv * t / KL)
    for b in range(1, 2**n):                                        # occupation operator
        s = np.array([(b >> i) & 1 for i in range(n)], bool)
        if pi[s].sum() < .5: continue
        e = np.sqrt(np.where(s, 1 - 1 / (2 * trel), 1)); top = np.linalg.eigvalsh(e[:, None] * S * e)[-1]
        q = (1 / (50 * trel)) / (1 - top); assert q <= 1 + EPS; worst['occ'] = max(worst['occ'], q)
print({k: round(float(v), 3) for k, v in worst.items()}, "(ratios to the proved bound; K is K*phi/n)")

# time-varying survival bound: product over time of sqrt(beta), random fixed trajectory
for _ in range(60):
    n = 6; a = rng.random((n, n)); pi = None; Ps = []
    base = a + a.T; np.fill_diagonal(base, 0); base /= base.sum(); pi = base.sum(1)
    for t in range(8):                                              # same pi: move mass round a 4-cycle
        c = base.copy(); i, j, k, l = rng.permutation(n)[:4]; d = .99 * min(c[i, j], c[k, l])
        for x, y, s in ((i, j, -1), (j, k, 1), (k, l, -1), (l, i, 1)): c[x, y] += s * d; c[y, x] += s * d
        assert np.allclose(c.sum(1), pi) and c.min() >= 0
        Ps.append((np.eye(n) + c / pi[:, None]) / 2)
    path = rng.integers(n, size=9); v = pi.copy(); v[path[0]] = 0; bound = 1
    for t, P in enumerate(Ps):
        D = np.ones(n); D[path[t]] = 0
        S = np.sqrt(pi)[:, None] * P / np.sqrt(pi)[None, :]
        bound *= np.sqrt(np.linalg.eigvalsh(D[:, None] * S * D)[-1])
        v = v @ P; v[path[t + 1]] = 0
    assert v.sum() <= bound + EPS
print("time-varying survival bound ok")

# size of K*phi/n by hill climbing over weighted graphs (information only, no claim)
for n in (5, 7):
    best = 0
    for s in range(3):
        x = rng.normal(0, 2, (n, n)); cur = 0; 
        for it in range(600):
            y = x + rng.normal(0, .7, (n, n)) * (rng.random((n, n)) < .2)
            c = np.exp(np.triu(y, 1)); c = np.triu(c, 1); c = c + c.T; c /= c.sum()
            val = c.sum(1) @ np.diag(green(c)) * phi_of(c) / n
            if val > cur: cur, x = val, y
        best = max(best, cur)
    print("n", n, "largest K*phi/n found", round(float(best), 3))
