"""Checks for the query bounds of approximate submodular minimization (README of this folder).
1. Hard instance f(S) = min(1, |S n (B - i*)|) - delta |S n B|, delta = 1/(2N): submodular, range in [-1, 1],
   unique minimizer on B is {i*}, every other trace on B costs at least delta, and f(S) is a function of
   |S n B| and of x_i = [i = i*] for the single element i of S n B (so one query = 2 search queries).
2. Modular f: the Jordan phase-estimation algorithm with theta_i = w_i/8 and M from the README; the exact
   expected excess sum_i |w_i| P[wrong sign_i] is at most eps/2 for random weights with sum |w_i| <= 2.
3. Classical counting bound for modular f with w_i = +-1/n', n' = 2^ceil(log2 n), and eps = 1/16."""
import itertools, math
import numpy as np
from fractions import Fraction as Fr

def subsets(n):
    return [frozenset(c) for r in range(n + 1) for c in itertools.combinations(range(n), r)]

# 1. hard instance, exact arithmetic, all n <= 6, every i*, B = first N elements (rest dummies)
for n in range(1, 7):
    for N in range(1, n + 1):
        d = Fr(1, 2 * N); B = set(range(N))
        for ist in range(N):
            f = lambda S: min(1, len((S & B) - {ist})) - d * len(S & B)
            F = {S: f(S) for S in subsets(n)}
            assert all(-1 <= v <= 1 for v in F.values())
            assert all(F[S] + F[T] >= F[S | T] + F[S & T] for S in F for T in F)
            m = min(F.values()); assert m == -d
            for S, v in F.items():
                if (S & B) != {ist}: assert v - m >= d
                else: assert v == m
                tr = S & B   # dependence only on |S n B| and the hit bit of a singleton trace
                hit = len(tr) == 1 and ist in tr
                assert v == (0 if len(tr) == 0 else (1 - hit if len(tr) == 1 else 1)) - d * len(tr)
print("1. hard instance: submodular, unique trace {i*}, gap >= delta, query reduces to search: checked for n <= 6")

# 2. Jordan phase estimation for modular f, exact outcome distributions per coordinate
def pe_dist(theta, M):
    D = theta - np.arange(M) / M                 # |sum_z e^{2 pi i z D}|^2 / M^2 in closed form
    num, den = np.sin(np.pi * M * D), M * np.sin(np.pi * D)
    small = np.abs(den) < 1e-12
    return np.where(small, 1.0, (num / np.where(small, 1, den)) ** 2)

rng = np.random.default_rng(1)
for n, eps in [(4, 0.5), (8, 0.25), (16, 0.25), (32, 0.5)]:
    ell = math.ceil(4 / eps) + 1
    m = math.ceil(math.log2(32 * n * ell / eps)); M = 2 ** m
    for trial in range(3):
        w = rng.uniform(-1, 1, n); w *= rng.uniform(0.2, 2) / np.abs(w).sum()
        w[:2] = [3e-4, -2e-4]            # tiny weights near zero
        exc = 0.0
        for wi in w:
            p = pe_dist(wi / 8, M); k = np.arange(M)
            est = ((k / M + 0.5) % 1.0) - 0.5          # wrap to [-1/2, 1/2)
            wrong = (est < 0) if wi > 0 else (est >= 0)
            assert abs(p.sum() - 1) < 1e-9
            exc += abs(wi) * p[wrong].sum()
        assert exc <= eps / 2, (n, eps, exc)
    print(f"2. modular n={n} eps={eps}: m={m} bits, {2 * m + 1} queries per run, expected excess <= eps/2 checked")

# 3. classical counting bound q >= ((1 - H(1/8)) n - log2(3/2)) / log2(2n + 1)
H = lambda p: -p * math.log2(p) - (1 - p) * math.log2(1 - p)
for n in [64, 1024, 2 ** 20]:
    q = ((1 - H(1 / 8)) * n - math.log2(1.5)) / math.log2(2 * n + 1)
    assert q > 0.4 * n / math.log2(2 * n + 1)
    print(f"3. n={n}: classical modular lower bound {q:.1f} queries")
print("all checks passed")
