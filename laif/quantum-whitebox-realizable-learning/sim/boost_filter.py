"""Boost-by-majority by filtering with amplitude-amplified sampling (Theorem 3).

Exact distributions on a finite domain. Round t samples m points from D_t ∝ α_t(r(x)) D(x), where r(x) counts the
earlier hypotheses that are correct at x, trains a consistent hypothesis (ERM) and skips the round when
μ_t = E_D α_t < τ = ε/(2T). Cost model: m samples at √(A_t/μ_t) each plus a threshold test at k·√(A_t/τ), with
A_t = max α_t. Asserts: final error ≤ ε, potential never increases on rounds whose weak error is ≤ 1/4, binomial
peak bound, and the cost divided by (d + 3)·T^{5/4}/√ε stays bounded.
"""
import math, sys
import numpy as np
from scipy.stats import binom

GAMMA = 0.25

def peak_check(nmax=100000):
    n = np.arange(1, nmax + 1)
    mode = np.floor((n + 1) * 0.75)
    pk = np.maximum(binom.pmf(mode, n, 0.75), binom.pmf(mode - 1, n, 0.75))
    assert np.all(pk <= 1 / np.sqrt(n)), "binomial peak bound"

def intervals(rng, N=2000):
    w = rng.pareto(1.2, N) + 1e-3; D = w / w.sum()
    a, b = sorted(rng.choice(N, 2, replace=False)); lab = np.zeros(N, bool); lab[a:b + 1] = True
    def erm(idx, y):
        pos = idx[y]
        h = np.zeros(N, bool)
        if len(pos): h[pos.min():pos.max() + 1] = True
        return h
    return D, lab, erm, 2

def parities(rng, n=9):
    N = 2 ** n; X = ((np.arange(N)[:, None] >> np.arange(n)) & 1).astype(np.uint8)
    w = rng.pareto(1.2, N) + 1e-3; D = w / w.sum()
    s = rng.integers(0, 2, n).astype(np.uint8); lab = (X @ s) % 2 == 1
    def erm(idx, y):
        A = X[idx].copy(); b = y.astype(np.uint8).copy(); r = 0; piv = []
        for col in range(n):
            rows = np.nonzero(A[r:, col])[0]
            if len(rows) == 0: continue
            p = r + rows[0]; A[[r, p]] = A[[p, r]]; b[[r, p]] = b[[p, r]]
            for q in range(len(A)):
                if q != r and A[q, col]: A[q] ^= A[r]; b[q] ^= b[r]
            piv.append(col); r += 1
            if r == len(A): break
        assert not np.any(b[r:]), "realizable sample must be consistent"
        sol = np.zeros(n, np.uint8)
        for i, col in enumerate(piv): sol[col] = b[i]
        return (X @ sol) % 2 == 1
    return D, lab, erm, n

def run(gen, eps, rng, delta=0.05):
    D, lab, erm, d = gen(rng)
    T = math.ceil(math.log(2 / eps) / (2 * GAMMA ** 2)); tau = eps / (2 * T)
    m = 4 * (d + 3); k = math.ceil(math.log(4 * T / delta))
    r = np.zeros(len(D), int); hyps = []; cost = 0.0
    beta = lambda t, rr: binom.cdf(T // 2 - rr, T - t, 0.5 + GAMMA)   # P(final correct count ≤ T/2)
    phi_prev = float(D @ beta(0, r))
    for t in range(T):
        alpha = binom.pmf(T // 2 - r, T - t - 1, 0.5 + GAMMA)
        A = binom.pmf(np.arange(T - t), T - t - 1, 0.5 + GAMMA).max()
        mu = float(D @ alpha)
        cost += k * math.sqrt(A / tau)
        if mu < tau:
            h = hyps[-1] if hyps else np.zeros(len(D), bool)
            werr = None
        else:
            p = D * alpha / mu
            idx = rng.choice(len(D), m, p=p)
            cost += m * math.sqrt(A / mu)
            h = erm(idx, lab[idx]); werr = float(p @ (h != lab))
        hyps.append(h); r = r + (h == lab)
        phi = float(D @ beta(t + 1, r))
        if werr is not None and werr <= 0.5 - GAMMA:
            assert phi <= phi_prev + 1e-12, "potential increased"
        phi_prev = phi
    err = float(D @ (r <= T // 2))
    return err, cost / ((d + 3) * T ** 1.25 / math.sqrt(eps))

def main(trials=20, seed=3):
    peak_check()
    rng = np.random.default_rng(seed)
    for name, gen in [("intervals", intervals), ("parities", parities)]:
        for eps in [1e-2, 1e-3, 1e-4]:
            res = [run(gen, eps, rng) for _ in range(trials)]
            errs = np.array([e for e, _ in res]); ratios = np.array([c for _, c in res])
            fail = float(np.mean(errs > eps))
            print(f"{name:9s} eps={eps:.0e} fail={fail:.3f} max err/eps={errs.max() / eps:.3f} "
                  f"cost/((d+3)T^1.25/sqrt eps): mean={ratios.mean():.2f} max={ratios.max():.2f}")
            assert fail <= 0.1, "too many failures"
            assert ratios.max() <= 20, "cost ratio too large"
    print("boost-by-filtering checks passed")

if __name__ == "__main__":
    main(*(int(a) for a in sys.argv[1:]))
