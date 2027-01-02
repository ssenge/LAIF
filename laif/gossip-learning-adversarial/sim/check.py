"""Checks for proofs/PROOFS.md: exact one-step inequalities, exact dynamic programs, simulation of the real protocol."""
import numpy as np
from math import comb, log
rng = np.random.default_rng(457)
H = lambda n: np.concatenate([[0], np.cumsum(1 / np.arange(1, n + 1))])

def binpmf(N, p):
    return np.array([comb(N, k) * p**k * (1 - p)**(N - k) for k in range(N + 1)])

def law(n, X, q, r):
    """Law of X' = (X - Bin(X,q)) + Bin(n-X,r)."""
    return np.convolve(binpmf(X, 1 - q), binpmf(n - X, r))

# 1. One-step inequality (Lemma 2), sigma >= 1, exact laws
worst = np.inf
for _ in range(4000):
    n = int(rng.integers(2, 40)); m = int(rng.integers(2, n + 1)); X = int(rng.integers(0, n + 1))
    sig = rng.choice([1., 1., 2., 5.]); b = rng.uniform(0, .5) / sig if rng.random() < .7 else .5 / sig
    gam = b * sig * m / n
    x = X / n; g = sig * rng.choice([0, 1, rng.random()]); a = (1 - x) * sig * rng.choice([0, 1, rng.random()])
    q = (1 - gam) * b * a + gam * (1 - 1 / m); r = (1 - gam) * b * x * g + gam / m
    gain = law(n, X, q, r) @ H(n) - H(n)[X]
    rhs = b * ((1 - x) * g - a) - gam * b * g - b * b * (g * g + a * a) + log(1 - gam)
    worst = min(worst, gain - rhs)
assert worst > -1e-10; print("1 one-step inequality, min slack", worst)

def kernels(n, rule):
    """rule(j,gj,k,gk) = prob. of action 1 next (m=2). Returns K[g] for g in {0,1}^2, X = count on action 1."""
    K = {}
    for g in [(0, 0), (0, 1), (1, 0), (1, 1)]:
        M = []
        for X in range(n + 1):
            x = X / n
            s1 = x * rule(1, g[0], 1, g[0]) + (1 - x) * rule(1, g[0], 2, g[1])
            s2 = x * rule(2, g[1], 1, g[0]) + (1 - x) * rule(2, g[1], 2, g[1])
            M.append(law(n, X, 1 - s1, s2))
        K[g] = np.array(M)
    return K

def explore_adopt(b, gam):
    return lambda j, gj, k, gk: gam / 2 + (1 - gam) * (b * gk * (k == 1) + (1 - b * gk) * (j == 1))

# 2. Exact worst adaptive adversary (rewards in {0,1}^2) by dynamic programming against Theorem 1
for n, T in [(10, 3000), (40, 3000), (40, 200)]:
    for b in [1 / n, min(.5, (log(2) / (2 * T))**.5), .2]:
        K = kernels(n, explore_adopt(b, b * 2 / n)); x = np.arange(n + 1) / n; V = np.zeros(n + 1)
        for _ in range(T):
            V = np.max([g[0] - x * g[0] - (1 - x) * g[1] + K[g] @ V for g in K], axis=0)
        bound = log(2) / b + 2 * b * T + 4 * T / n
        assert V[n // 2] <= bound
        print(f"2 n={n} T={T} beta={b:.4f}: worst regret {V[n//2]:.1f} <= {bound:.1f}")

# 3. Theorem 2 (every Property 1 protocol, m=2): random and extreme rules, hard pair of reward laws
low = np.inf
for trial in range(400):
    n = 2 * int(rng.integers(1, 9)); d = 1 / (4 * n)
    tab = rng.random(16) if trial % 2 else rng.integers(0, 2, 16).astype(float)
    if trial % 5 == 0: K = kernels(n, explore_adopt(rng.random() * .5, rng.random() / n))
    else: K = kernels(n, lambda j, gj, k, gk: tab[8 * (j - 1) + 4 * gj + 2 * (k - 1) + gk])
    x = np.arange(n + 1) / n; T = int(rng.choice([1, 2, 3, 10, 300, 3000])); Rs = []
    for s, loss in [(1, d * (1 - x)), (-1, d * x)]:
        P = (1 + s * d) / 2 * K[(1, 0)] + (1 - s * d) / 2 * K[(0, 1)]
        v = np.zeros(n + 1)
        for _ in range(T): v = loss + P @ v
        Rs.append(v[n // 2])
    low = min(low, max(Rs) * n / T)
assert low >= 1 / 100; print("3 min over rules of n R(T)/T =", low)

# 4. Theorem 3, case 2: exact drift of log(1+X) in all-ones rounds, at most -gamma/6 (gamma = c * 0.002 * d * m/n)
worst = -9.
for n, m in [(12, 2), (12, 12), (60, 2), (60, 3), (60, 10), (240, 2), (240, 8), (240, 240)]:
    f = np.log1p(np.arange(n + 1))
    for X in sorted({*range(1, 13), n // m, n // 2, 3 * n // 4, n - 1, n}):
        x = X / n
        for d in [.01, .1, .5, 1.]:
            for c in [1e-3, .5, .999]:
                gam = c * .002 * d * m / n
                P = law(n, X, gam * (1 - 1 / m) + (1 - gam) * d * (1 - x), gam / m + (1 - gam) * d * x)
                worst = max(worst, (P @ f - f[X]) / gam)
assert worst <= -1 / 6; print("4 largest drift of log(1+X) divided by gamma:", worst)

# 5. Real protocol, agent by agent, one switch of the best action
def simulate(n, m, T, b, gam, switch):
    act = np.arange(n) % m; tot = np.zeros(m); got = 0.
    for t in range(T):
        g = np.zeros(m); g[0 if t < switch else 1] = 1.
        got += g[act].mean(); tot += g
        nb = act[rng.integers(0, n, n)]
        new = np.where(rng.random(n) < b * g[nb], nb, act)
        act = np.where(rng.random(n) < gam, rng.integers(0, m, n), new)
    return tot.max() - got
n, m, T = 1000, 4, 20000; b = (log(m) / (2 * T))**.5 * 8      # beta = 0.047
bound = log(m) / b + 2 * b * T + 2 * m * T / n
Rw = simulate(n, m, T, b, b * m / n, T // 4); R0 = simulate(n, m, T, b, 0., T // 4)
assert Rw <= bound and R0 >= .4 * T
print(f"5 n={n} m={m} T={T} beta={b:.3f}: regret with exploration {Rw:.0f} (bound {bound:.0f}), without {R0:.0f}")
