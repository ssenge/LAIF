"""Numerical checks for proofs/PROOFS_FINITE_P.md: bound (b), Lemma 4, the domination by W, Theorem 1 on small graphs."""
import numpy as np
rng = np.random.default_rng(1)
PS = [1.1, 1.3, 1.5, 1.9, 2.0, 2.5, 3.0, 4.0, 7.0]
E = np.e
phi = lambda s, p: np.sign(s) * np.abs(s) ** (p - 1)
step = lambda p: 1.0 if p < 2 else p - 1
A = lambda p: 6 / (p - 1) if p < 2 else (p - 1) * 6 ** (p - 2)
K = lambda p: A(p) + E ** step(p)

def mean(y, p):  # bisection for the l^p mean
    lo, hi = y.min(), y.max()
    for _ in range(70):
        x = (lo + hi) / 2
        if phi(y - x, p).sum() > 0: lo = x
        else: hi = x
    return (lo + hi) / 2

def weights(z, p):
    b = phi(z, p) - phi(z - step(p), p)
    assert (b > 0).all()
    return b / b.sum()

def check_b():
    a = np.concatenate([np.linspace(0, 12, 1201), np.geomspace(12, 1e3, 300)])
    z = np.concatenate([-a[::-1], a])[:, None]
    g = np.concatenate([np.geomspace(1e-6, 1, 200), np.linspace(1, 60, 600)])[None]
    for p in PS:
        beta = phi(z, p) - phi(z - step(p), p)
        r = ((phi(z + g, p) - phi(z, p)) / beta * np.exp(-g)).max()
        print(f"p={p}: sup ratio (b) {r:.3f} <= A_p {A(p):.3f}")
        assert r <= A(p)

def check_lemma(trials=1500):
    for p in PS:
        worst = -np.inf
        for i in range(trials):
            d = int(rng.integers(1, 200)); scale = 10 ** rng.uniform(-2, 3)
            kind = i % 4
            if kind == 0: y = rng.normal(size=d) * scale
            elif kind == 1: y = np.r_[np.zeros(d), -scale]                            # equal children, one low parent
            elif kind == 2: y = np.r_[rng.uniform(-1, 1, d), [scale] * 5, [-scale] * 5]  # cluster near the mean
            else: y = np.r_[np.linspace(0, scale, d), -scale * rng.uniform(0, 3, 3)]  # children at many heights
            z = y - mean(y, p)
            h = np.zeros(len(z)); k = int(rng.integers(1, len(z) + 1))
            idx = rng.choice(len(z), k, replace=False) if i % 8 < 4 else np.argsort(np.abs(z))[:k]  # random or nearest
            h[idx] = rng.exponential(size=k) * 10 ** rng.uniform(-1, 2)
            bound = np.log((weights(z, p) * np.exp(h - h.max())).sum()) + h.max() + np.log(K(p))
            worst = max(worst, mean(z + h, p) - bound)
        print(f"p={p}: max (shift - bound) {worst:.3f}")
        assert worst <= 1e-7

def tree(m, depth):
    nb = [[]]; layer = [0]
    for _ in range(depth):
        new = []
        for u in layer:
            for _ in range(m):
                nb.append([u]); nb[u].append(len(nb) - 1); new.append(len(nb) - 1)
        layer = new
    return nb

def check_dynamics():
    for nb in (tree(3, 3), tree(12, 1), tree(1, 12)):
        n = len(nb); dist = np.zeros(n)
        for u in range(1, n): dist[u] = dist[nb[u][0]] + 1
        for p in (1.3, 1.5, 3.0, 4.0):
            for f0 in (dist / dist.max(), rng.random(n)):
                S = np.array([mean(f0[nb[u]], p) for u in range(n)])
                psi = np.abs(S - f0).max(); R = np.ptp(f0)
                up = [weights((f0[nb[u]] - S[u]) / psi, p) for u in range(n)]
                dn = [weights(-(f0[nb[u]] - S[u]) / psi, p) for u in range(n)]
                taus = []
                for _ in range(3):
                    f = f0.copy(); W = np.ones(n); V = np.ones(n); tau = None; t = 0
                    while tau is None or t < 5 * n:
                        t += 1; u = int(rng.integers(n))
                        f[u] = mean(f[nb[u]], p)
                        W[u] = E * K(p) * up[u] @ W[nb[u]]; V[u] = E * K(p) * dn[u] @ V[nb[u]]
                        assert (f <= f0 + psi * np.log(W) + 1e-9).all()
                        assert (f >= f0 - psi * np.log(V) - 1e-9).all()
                        if t > 100 * n: W[:] = np.minimum(W, 1e200); V[:] = np.minimum(V, 1e200)
                        if tau is None and np.ptp(f) <= R / 2: tau = t
                    taus.append(tau)
                assert np.mean(taus) >= n * R / (16 * E * K(p) * psi)

check_b(); check_lemma(); check_dynamics()
print("all checks passed")
