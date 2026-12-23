"""Lemma 9: average number of indices that hit a scale, for several distributions of weights, maximum over the scales. Argument: seed."""
import sys, numpy as np
rng = np.random.default_rng(int(sys.argv[1])); m = 7; n = 4 ** m; j = np.arange(1, n + 1.0)
cases = {'equal': np.ones(n), 'one large': np.r_[n * 1., np.ones(n - 1)], 'powers of two': 2. ** -(j % 40), '1/j': 1 / j, '1/j^2': j ** -2, 'exponential': 2. ** -np.minimum(j, 900), 'sparse': (j <= 64) * 1., 'mixed': np.where(j <= 16, 4. ** (16 - j), 1), 'Cauchy': np.abs(rng.standard_cauchy(n))}
for name, w in cases.items():
    hits = {}; runs = 400
    for _ in range(runs):
        W = np.cumsum(rng.permutation(w))[4 ** np.arange(m + 1) - 1]
        for i in range(m):
            if W[i + 1] > 0:
                hi = int(np.floor(np.log2(W[i + 1]))); lo = int(np.floor(np.log2(W[i]))) if W[i] > 0 else hi - 60
                for d in range(max(lo, hi - 60), hi + 1): hits[d] = hits.get(d, 0) + 1    # W_i < 2^(d+1) and W_(i+1) >= 2^d
    top = max(hits.values()) / runs; assert top < 3; print('%-14s largest average number of hits %.2f' % (name, top))
