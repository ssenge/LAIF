"""Checks of the inequalities and of the growth rates used in proofs/PROOFS.md."""
import numpy as np
rng = np.random.default_rng(375)

def torus(m, d):
    idx = np.arange(m**d).reshape((m,)*d)
    return np.concatenate([np.stack([idx.ravel(), np.roll(idx, -1, a).ravel()], 1) for a in range(d)])

def tau(f, E, eps, every):
    """Consensus time, osc tested every `every` rings (rounded up)."""
    f, t, B = f.tolist(), 0.0, E.tolist()
    while True:
        for e in rng.integers(len(B), size=every):
            x, y = B[e]
            f[x] = f[y] = (f[x] + f[y])/2
        t += rng.gamma(every)/len(B)
        if max(f) - min(f) <= eps:
            return t

def spike(n, M):
    f = np.zeros(n); f[0] = M
    return f

# exponent identity of Section 3 and the choice of N
for d in (2, 3, 4, 7):
    for p in (1.01, 1.5, 2, 5, 40):
        assert abs(2/(d*p) - (2/d+1-p) - (p-1)*(1-2/(d*p))) < 1e-9 and (p-1)*(1-2/(d*p)) > 0
        a, q = 1/(d*p), min(1, p-1)
        N = 12/(a*d*q)
        assert N >= 1 and a < 2/(d*p) and abs(a*d*q*N/2 - 6) < 1e-9
u = np.linspace(1e-3, 500, 100000)                       # Fact B
assert np.all((1+u)*np.log1p(u) - u >= u*np.log(u/np.e) - 1e-9)

# Lemma 2 drift, ring identities, lambda, character increments, sign flip
kap = 1 - 1/np.e
for m, d in ((3, 2), (5, 2), (8, 2), (4, 3)):
    E, n = torus(m, d), m**d
    L = np.zeros((n, n))
    for x, y in E:
        L[x, x] += .5; L[y, y] += .5; L[x, y] -= .5; L[y, x] -= .5
    lam = np.linalg.eigvalsh(L)[1]
    assert abs(lam - (1-np.cos(2*np.pi/m))) < 1e-9 and 8/m**2 <= lam + 1e-9 <= 2*np.pi**2/m**2 + 1e-6
    phi = np.exp(2j*np.pi*(np.arange(n)//m**(d-1))/m)
    assert np.allclose(L@phi, lam*phi) and np.abs(phi[E[:, 0]]-phi[E[:, 1]]).max() <= 2*np.pi/m
    th = max(1, 1/lam)
    for _ in range(200):
        h = rng.standard_normal(n)*np.exp(rng.uniform(0, 4)*rng.standard_normal(n)); h -= h.mean()
        S, de = h@h, h[E[:, 0]]-h[E[:, 1]]
        l = de**2/(2*S)
        assert l.max() <= 1+1e-12 and l.sum() >= lam-1e-9 and ((1-np.minimum(l, 1))**th-1).sum() <= -kap+1e-9
        x, y = E[rng.integers(len(E))]; g = h.copy(); g[x] = g[y] = (h[x]+h[y])/2
        assert abs(S-g@g-(h[x]-h[y])**2/2) < 1e-9*S
        assert abs((g-h)@phi + (h[x]-h[y])*(phi[x]-phi[y])/2) < 1e-9*np.sqrt(S)
        b = rng.standard_normal(n)
        assert max(np.ptp(h+b), np.ptp(h-b)) >= np.ptp(h)-1e-9
        assert abs(h@phi) <= n*np.ptp(h)/2+1e-9

# 2-d torus: tau of one spike M grows linearly in M while M/eps << n, for M = n^(1/2) (p = 2), and like m^2 for M = n (p = 1)
eps, r2, r1 = .5, [], []
for m in (16, 32, 64):
    E, n = torus(m, 2), m*m
    r2.append(np.mean([tau(spike(n, m), E, eps, n//4) for _ in range(20)])/m)
for m in (8, 16, 32):
    E, n = torus(m, 2), m*m
    r1.append(np.mean([tau(spike(n, n), E, eps, n//4) for _ in range(6)])/m**2)
print("torus p=2: tau/n^(1/2)", np.round(r2, 3)); print("torus p=1: tau/n", np.round(r1, 3))
assert max(r2)/min(r2) < 1.7 and max(r1)/min(r1) < 1.7

# expander (4-regular, two random cycles): tau/ln n bounded, and below the bound of Theorem 5(a)
r = []
for n in (128, 512, 2048):
    c = [rng.permutation(n) for _ in range(2)]
    E = np.concatenate([np.stack([a, np.roll(a, 1)], 1) for a in c])
    A = np.zeros((n, n)); np.add.at(A, (E[:, 0], E[:, 1]), 1); A += A.T
    lam = np.linalg.eigvalsh((np.diag(A.sum(1))-A)/2)[1]
    T = np.mean([tau(spike(n, n), E, eps, n//8) for _ in range(5)])
    assert T <= 2/lam*(np.log(n/eps)+2)
    r.append(T/np.log(n))
print("expander: tau/ln n", np.round(r, 3))
assert max(r)/min(r) < 1.7
print("all checks passed")
