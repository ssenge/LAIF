"""Exact checks of the Theorem 3 chain (Max-q-XORSAT, q = 3) on random symmetric one-local rules.
Coins uniform on K values, Dp clauses per vertex, signs uniform. Rule f(own, multiset of (J, sorted other coins)).
Checks: E[J prod F] = q E[n g] + R with |R| <= sum_{k>=2} C(q,k) 2^{k-2} (|n|^2 + |r|^2);
Dp (|n|^2 + |r|^2) <= Var f; sqrt(Dp) E[n g] = E[f S]; value <= (q/2) K_q / sqrt(Dp) + explicit errors."""
import itertools, math, numpy as np
from scipy.stats import norm
rng = np.random.default_rng(2); q = 3
I = lambda nu: 2 * norm.pdf(norm.ppf((1 + nu) / 2))
t = np.linspace(0, 6, 60001); Kq = ((2 * norm.cdf(t) - 1) ** (q - 1) * 2 * norm.pdf(t)).max()
for K, Dp in ((2, 2), (2, 3), (3, 2)):
    betas = [(J,) + tuple(sorted(b)) for J in (1, -1) for b in itertools.product(range(K), repeat=q - 1)]
    braw = [(J,) + b for J in (1, -1) for b in itertools.product(range(K), repeat=q - 1)]   # uniform law
    keyof = lambda tpl: tuple(sorted((x[0],) + tuple(sorted(x[1:])) for x in tpl))
    confs = list(itertools.product(range(len(braw)), repeat=Dp))
    for trial in range(40):
        f = {}
        def fv(a, tpl):
            k = (a, keyof(tpl))
            if k not in f: f[k] = rng.choice([-1.0, 1.0]) if trial % 2 else rng.uniform(-1, 1)
            return f[k]
        Fv = np.array([[fv(a, [braw[i] for i in c]) for c in confs] for a in range(K)])   # (K, |confs|)
        first = np.array([c[0] for c in confs])
        F = np.array([[Fv[a][first == j].mean() for j in range(len(braw))] for a in range(K)])  # F(a; beta)
        mu0 = F.mean(); m = F.mean(1) - mu0; n = F.mean(0) - mu0; r = F - mu0 - m[:, None] - n[None, :]
        # clause value: own coins a_1..a_q, sign J; beta_i = (J, a_{-i})
        idx = {b: j for j, b in enumerate(braw)}; val = 0.0; ng = 0.0
        g = np.array([b[0] * np.prod([mu0 + m[x] for x in b[1:]]) for b in braw])
        for J in (1, -1):
            for a in itertools.product(range(K), repeat=q):
                pr = J
                for i in range(q): pr *= F[a[i], idx[(J,) + a[:i] + a[i + 1:]]]
                val += pr
        val /= 2 * K ** q; ng = np.mean(n * g)
        nr2 = np.mean(n ** 2) + np.mean(r ** 2)
        R = val - q * ng; bound = sum(math.comb(q, k) * 2 ** (k - 2) for k in range(2, q + 1)) * nr2
        assert abs(R) <= bound + 1e-12, (R, bound)
        assert Dp * nr2 <= np.mean(Fv ** 2) - mu0 ** 2 + 1e-12
        S = np.array([sum(g[i] for i in c) for c in confs]) / np.sqrt(Dp)
        assert abs(np.mean(Fv * S[None, :]) - np.sqrt(Dp) * ng) < 1e-12
        sat = 0.5 + val / 2
        assert sat <= 0.5 + (q / 2) * (Kq + 2 / np.sqrt(Dp)) / np.sqrt(Dp) + 0.5 * bound + 1e-12
    print("K %d Dp %d ok" % (K, Dp), flush=True)
print("Theorem 3 chain checks ok")
