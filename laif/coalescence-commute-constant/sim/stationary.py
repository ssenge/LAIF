"""NEARLY_EQUAL.md: lower sums for the two integrals in the proof of Theorem N, and tests of Theorem S and of the bound
of Section 4 in exact fractions on random networks with 2 to 4 states."""
import itertools
import random
from fractions import Fraction as Fr

import numpy as np


def lower(start, step=1e-5, end=8.0):
    """Lower sum of 2 * integral over [start, infinity) of exp(-t - t^2/2 - t^3/3); the integrand decreases."""
    t = np.arange(round(start / step) + 1, round(end / step) + 1) * step
    return 2 * step * np.exp(-t - t**2 / 2 - t**3 / 3).sum()


r1, r2 = lower(0.0), lower(0.4)
assert r1 > 1.15641 and r2 > 0.51541 and r1 / 2 + 0.819 * r2 > 1
print("lower sums %.6f %.6f" % (r1, r2))


def solve(A, b):
    n = len(A)
    A = [row[:] + [v] for row, v in zip(A, b)]
    for i in range(n):
        p = next(k for k in range(i, n) if A[k][i])
        A[i], A[p] = A[p], A[i]
        A[i] = [v / A[i][i] for v in A[i]]
        for k in range(n):
            if k != i and A[k][i]:
                f = A[k][i]
                A[k] = [u - f * v for u, v in zip(A[k], A[i])]
    return [row[n] for row in A]


def mean_time(states, moves, stopped):
    """Mean time until a stopped state is reached, for all states."""
    free = [s for s in states if not stopped(s)]
    index = {s: i for i, s in enumerate(free)}
    A = [[Fr(0)] * len(free) for _ in free]
    for s, i in index.items():
        for t, rate in moves(s):
            A[i][i] += rate
            if t in index:
                A[i][index[t]] -= rate
    x = solve(A, [Fr(1)] * len(free))
    return {s: x[index[s]] if s in index else Fr(0) for s in states}


def product(values):
    out = Fr(1)
    for v in values:
        out *= v
    return out


random.seed(3)
worst = {}
for trial in range(60):
    n = random.choice((2, 3, 3, 4))
    c = [[Fr(0)] * n for _ in range(n)]
    for x in range(n):
        for y in range(x):
            c[x][y] = c[y][x] = Fr(2) ** random.randint(-6, 6)
    weights = [Fr(2) ** random.randint(-5, 5) for _ in range(n)]
    pi = [w / sum(weights) for w in weights]
    one = lambda x: [(y, c[x][y] / pi[x]) for y in range(n) if y != x]
    H = [mean_time(range(n), one, lambda x: x == y) for y in range(n)]         # H[y][x]
    D = [sum(pi[x] * H[y][x] for x in range(n)) for y in range(n)]
    K = sum(pi[y] * D[y] for y in range(n))
    h = {}
    for j in (2, 3):
        mean = Fr(0)
        for U in itertools.product(range(n), repeat=j):
            key = frozenset(U)
            if key not in h:
                v = mean_time(range(n), one, key.__contains__)
                h[key] = sum(pi[x] * v[x] for x in range(n))
            mean += product(pi[u] for u in U) * h[key]
        assert mean <= K / j                                                    # Theorem S
        worst["targets", j] = max(worst.get(("targets", j), 0), float(mean * j / K))
    for k in (2, 3):
        states = list(itertools.product(range(n), repeat=k))
        moves = lambda s: [(s[:i] + (y,) + s[i + 1:], rate) for i in range(k) for y, rate in one(s[i])]
        v = mean_time(states, moves, lambda s: len(set(s)) < k) if n >= k else {s: Fr(0) for s in states}
        mean = sum(product(pi[x] for x in s) * v[s] for s in states)
        assert mean <= K / (k * (k - 1))                                        # Section 4
        worst["collision", k] = max(worst.get(("collision", k), 0), float(mean * k * (k - 1) / K))
print("all tests passed; largest ratios to the bounds:", {" ".join(map(str, k)): round(v, 4) for k, v in worst.items()})
