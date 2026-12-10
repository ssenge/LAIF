"""Exact checks of Theorem 2 chain on random symmetric one-local rules: w uniform on K values, f(own, neighbours)
symmetric, values in [-1,1]. Asserts: (i) E[XuXv] = mu0^2 + 2E[mn] + E[r r'], (ii) -sqrt D E[mn] = E[f S],
(iii) E[fS] <= sigma I(sigma) + 2 W1 (W1 computed exactly), (iv) C <= kappa + 5/(2 sqrt D). Also hill-climbs f."""
import itertools, numpy as np
from scipy.stats import norm
rng = np.random.default_rng(0)
I = lambda nu: 2 * norm.pdf(norm.ppf((1 + nu) / 2))
KAP = 0.336493

def analyse(f, K, D):
    tup = list(itertools.product(range(K), repeat=D))
    Fv = np.array([[f[a][tuple(sorted(t))] for t in tup] for a in range(K)])      # (K, K^D) own x neighbours
    nb0 = np.array([t[0] for t in tup])
    Fab = np.array([[Fv[a][nb0 == b].mean() for b in range(K)] for a in range(K)])  # F(a,b)
    corr = np.mean(Fab * Fab.T)
    mu0 = Fab.mean(); m = Fab.mean(1) - mu0; n = Fab.mean(0) - mu0; r = Fab - mu0 - m[:, None] - n[None, :]
    assert abs(corr - (mu0**2 + 2 * np.mean(m * n) + np.mean(r * r.T))) < 1e-12
    assert D * np.mean(r * r) <= np.mean(Fv**2) - mu0**2 + 1e-12
    S = -np.array([sum(m[i] for i in t) for t in tup]) / np.sqrt(D)
    EfS = np.mean(Fv * S[None, :]); assert abs(EfS + np.sqrt(D) * np.mean(m * n)) < 1e-12
    sig = np.sqrt(np.mean(m * m)); C = -np.sqrt(D) / 2 * corr
    if sig > 1e-9:
        u = (np.arange(4000) + 0.5) / 4000; W1 = np.mean(np.abs(np.quantile(S, u, method="inverted_cdf") - sig * norm.ppf(u)))
        assert EfS <= sig * I(min(sig, 1)) + 2 * W1 + 2e-3, (EfS, sig, W1)
    assert C <= KAP + 2.5 / np.sqrt(D) + 1e-12
    return C

for K, D in ((2, 3), (3, 3), (2, 6), (3, 4)):
    keys = sorted(set(tuple(sorted(t)) for t in itertools.product(range(K), repeat=D)))
    best = -1
    for trial in range(30):
        f = [{k: rng.uniform(-1, 1) for k in keys} for _ in range(K)]
        c = analyse(f, K, D)
        for it in range(150):                       # hill climb on +-1 values
            a = rng.integers(K); k = keys[rng.integers(len(keys))]; old = f[a][k]; f[a][k] = rng.choice([-1.0, 1.0])
            c2 = analyse(f, K, D)
            if c2 >= c: c = c2
            else: f[a][k] = old
        best = max(best, c)
    print("K %d D %d  best C found %.4f  bound kappa + 2.5/sqrt D = %.4f" % (K, D, best, KAP + 2.5 / np.sqrt(D)), flush=True)
print("Theorem 2 chain checks ok")
