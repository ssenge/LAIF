"""Checks for the parameter-free version (Theorem 4).

(1) Cut estimate: for sigma with K eigenvalues (1-mu)/K and D eigenvalues mu/D, the index of the largest gap
    between consecutive rows of lam ~ SW(n0, spec sigma) equals K once n0 is large (here n0 = 40 K^3 + 2000).
(2) Self-normalized test: X_1..X_N independent, weights w with sum 0, S = sum w_i X_i,
    V = (sum w^2/(N-1)) sum (X_i - mean X)^2, reject iff S > sqrt(V/alpha). Under exchangeable X the rejection
    rate is at most alpha (checked on heavy-tailed X), and the permutation variance identity
    Var_pi(sum w_pi(i) x_i) = V holds exactly (checked by enumeration on small N).
Run: python -I param_free_checks.py   (one core, about a minute)
"""
import bisect, itertools
import numpy as np


def rsk_shape(w):
    rows = []
    for x in w:
        for r in rows:
            i = bisect.bisect_right(r, x)
            if i == len(r):
                r.append(x); x = None; break
            r[i], x = x, r[i]
        if x is not None:
            rows.append([x])
    return [len(r) for r in rows]


rng = np.random.default_rng(20261208)

# (1)
for K, D, mu in [(1, 200, 0.3), (2, 400, 0.1), (4, 300, 0.2), (8, 1000, 0.05), (12, 800, 0.3)]:
    n0 = 40 * K ** 3 + 2000
    p = np.r_[np.full(K, (1 - mu) / K), np.full(D, mu / D)]
    hits = 0
    for _ in range(40):
        lam = np.array(rsk_shape(rng.choice(K + D, size=n0, p=p).tolist()) + [0])
        hits += int(np.argmax(lam[:-1] - lam[1:])) + 1 == K
    assert hits == 40, (K, D, mu, hits)
    print(f"(1) K={K} D={D} mu={mu} n0={n0}: largest row gap at K in 40/40 samples")

# (2) exact permutation variance on small N
for _ in range(30):
    N = 6; w = np.array([1, 1, 1, 1, -2, -2], float); x = rng.standard_normal(N)
    vals = [float(np.dot(w[list(pi)], x)) for pi in itertools.permutations(range(N))]
    V = (w ** 2).sum() / (N - 1) * ((x - x.mean()) ** 2).sum()
    assert abs(np.mean(vals)) < 1e-9 and abs(np.var(vals) - V) < 1e-9
print("(2) permutation variance identity: exact on 30 random inputs")
alpha, R = 0.1, 8
w = np.r_[np.ones(2 * R), -2 * np.ones(R)]
rej = 0; T = 20000
for _ in range(T):
    x = rng.standard_t(2.5, size=3 * R) ** 3  # heavy tails
    S = np.dot(w, x); V = (w ** 2).sum() / (3 * R - 1) * ((x - x.mean()) ** 2).sum()
    rej += S > np.sqrt(V / alpha)
rate = rej / T
assert rate <= alpha + 3 * np.sqrt(alpha / T), rate
print(f"(2) self-normalized test, heavy-tailed exchangeable data: rejection rate {rate:.4f} <= alpha = {alpha}")
print("all asserts passed")
