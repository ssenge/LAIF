"""Exact check of the finite certificate behind Theorem 1, and the constants of Theorems 1 and 3.

For two agents at a_i = q^i/2 and b_j = 1 - q^j/2, add to the total welfare over i + j = N the truthfulness
inequalities of every pair i + j = n (2 <= n <= N) with weight q^(N-n+1). For each profile the result is the
expectation of a piecewise linear function of the facility, so its largest value over all laws on [0,1] is
attained at a kink or an end point. The sum of these maxima must be N - 1. All of this uses exact fractions.
"""
from fractions import Fraction as F
from math import log


def largest_welfare(q, N):
    a = [q**i / 2 for i in range(N + 1)]
    b = [1 - x for x in a]
    phi = {}  # profile -> {point: weight of the expected distance to that point}

    def add(profile, t, w):
        d = phi.setdefault(profile, {})
        d[t] = d.get(t, 0) + w

    for i in range(1, N):
        add((i, N - i), a[i], 1)
        add((i, N - i), b[N - i], 1)
    for n in range(2, N + 1):
        c = q ** (N - n + 1)
        for i in range(1, n):
            j = n - i
            add((i - 1, j), a[i - 1], c)  # the agent at a_{i-1} does not gain by reporting a_i
            add((i, j), a[i - 1], -c)
            add((i, j - 1), b[j - 1], c)  # the agent at b_{j-1} does not gain by reporting b_j
            add((i, j), b[j - 1], -c)
    return sum(max(sum(w * abs(t - y) for t, w in d.items()) for y in [F(0), F(1), *d]) for d in phi.values())


for q, N in [(F(1, 2), 3), (F(16, 25), 5), (F(4, 5), 10), (F(23, 25), 30)]:
    assert largest_welfare(q, N) == N - 1
    ratio = sum(1 + abs(q**i - q ** (N - i)) / 2 for i in range(1, N)) / (N - 1)
    if N % 2 == 0:
        K = N // 2
        assert ratio == 1 + q * (1 - q ** (K - 1)) * (1 - q**K) / ((N - 1) * (1 - q))
    print(f"q = {q}, N = {N}: exact certificate, ratio >= {float(ratio):.7f}")
assert ratio > F(105, 88)

lo, hi = 0.1, 0.5  # 1/y - 1 + 2 ln y is positive at lo, negative at hi, with one zero between
for _ in range(100):
    y = (lo + hi) / 2
    lo, hi = (y, hi) if 1 / y - 1 + 2 * log(y) > 0 else (lo, y)
D = (1 - y) ** 2 / (2 * log(1 / y))
assert abs(D - y * (1 - y)) < 1e-12 and D > 0.2036
print(f"floating point: y0 = {y:.6f}, 1 + D = {1 + D:.7f}")
print("odd n, 1 + (1 - 1/n) D:", ", ".join(f"{n}: {1 + (1 - 1 / n) * D:.4f}" for n in (3, 5, 7, 19, 21)))
