# Idealized simulation of r-round quantum batched elimination: amplitude estimation with precision eps
# costs ceil(C/eps * log(1/delta)) queries and errs by more than eps with probability delta.
# Asserts regret <= 10 K^{1-1/r} T^{1/r} log(TK) on random and hard instances.
import numpy as np
rng = np.random.default_rng(3)
C = 1.0
def run(mu, T, r):
    K = len(mu); best = mu.max(); delta = 1 / (T * K); L = np.log(1 / delta)
    alive = np.arange(K); used = 0; regret = 0.0
    for j in range(1, r):
        s_j = K * (T / K) ** (j / r)
        eps = max(K * L * C / s_j, 1e-12)
        q = int(np.ceil(C / eps * L))
        if used + q * len(alive) > T: break
        used += q * len(alive); regret += q * np.sum(best - mu[alive])
        err = rng.uniform(-eps, eps, len(alive))
        bad = rng.random(len(alive)) < delta            # failed estimate: arbitrary error
        err[bad] = rng.uniform(-1, 1, bad.sum())
        est = mu[alive] + err
        alive = alive[est >= est.max() - 2 * eps]
    rest = T - used                                   # last round: spread the rest over survivors
    regret += rest / len(alive) * np.sum(best - mu[alive])
    return regret
worst = 0
for trial in range(300):
    K = int(rng.integers(2, 50)); T = int(10 ** rng.uniform(3, 9)); r = int(rng.integers(1, 7))
    kind = trial % 3
    if kind == 0: mu = rng.uniform(0, 1, K)
    elif kind == 1: mu = np.full(K, 0.5); mu[0] += 10 ** rng.uniform(-6, -1)
    else: mu = 0.5 + rng.uniform(0, 1, K) * K / T ** (1 / r) / K
    R = run(mu, T, r); bound = 10 * K ** (1 - 1 / r) * T ** (1 / r) * np.log(T * K)
    worst = max(worst, R / bound)
    assert R <= bound, (K, T, r, R, bound)
print("ok worst ratio", round(worst, 3))
