# Idealized simulation of the r-round elimination of Theorem 4 for finite-action linear bandits.
# One round with precision eps costs A/eps calls (the design estimate of the cited lemma) and returns
# every surviving mean within eps, except with probability delta, when the errors are arbitrary.
# Calls go only to the design support, a subset of the survivors (here: d survivors, or all if fewer).
# Asserts regret <= 5 r A^{1-1/r} T^{1/r} + r on random and hard instances.
import numpy as np
rng = np.random.default_rng(5)

def run(X, theta, T, r, A):
    mu = X @ theta; best = mu.max(); K, d = X.shape; delta = 1 / T
    alive = np.arange(K); used = 0; regret = 0.0
    for j in range(1, r):
        s_j = A * (T / A) ** (j / r); eps = A / s_j; q = int(np.ceil(A / eps))
        if used + q > T: break
        used += q
        supp = alive[rng.permutation(len(alive))[:d]]   # the support of a design inside the survivors
        regret += q * np.mean(best - mu[supp])          # calls spread over the support
        err = rng.uniform(-eps, eps, len(alive))
        if rng.random() < delta: err = rng.uniform(-1, 1, len(alive))
        est = mu[alive] + err
        alive = alive[est >= est.max() - 2 * eps]
    regret += (T - used) * np.mean(best - mu[alive])    # last round on the survivors
    return regret

worst = 0
for trial in range(300):
    d = int(rng.integers(2, 20)); K = int(rng.integers(d, 200)); r = int(rng.integers(1, 7))
    A = d * np.sqrt(np.log(K * 1e6))                    # stand-in for d log(dT) min{sqrt(log KT), sqrt d}
    T = int(A * 2 ** r * 10 ** rng.uniform(0, 6))
    X = rng.normal(size=(K, d)); X /= np.linalg.norm(X, axis=1, keepdims=True)
    kind = trial % 3
    if kind == 0: theta = rng.normal(size=d)
    elif kind == 1: theta = X[0] + 10 ** rng.uniform(-6, -1) * rng.normal(size=d)   # near-ties
    else: X[:, 0] = 1; theta = np.zeros(d); theta[1:] = rng.normal(size=d - 1) * A / T ** (1 / r)
    theta = theta / (2 * max(1e-12, np.abs(X @ theta).max()))   # means in [-1/2, 1/2], then shift
    X = np.hstack([X, np.ones((K, 1))]); theta = np.append(theta, 0.5)   # means in [0, 1]
    R = run(X, theta, T, r, A); bound = 5 * r * A ** (1 - 1 / r) * T ** (1 / r) + r
    worst = max(worst, R / bound)
    assert R <= bound, (d, K, T, r, R, bound)
print("ok worst ratio", round(worst, 3))
