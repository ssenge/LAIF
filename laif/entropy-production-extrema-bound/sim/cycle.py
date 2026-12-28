"""Three-state cycle with k+ = 3, k- = 1 (Theorem 5(b)); floating point, not part of the proof. Needs numpy.
Prints U_ext (compare Table I of [1]) and the first level k at which the optimal end values violate
E[(M - l); L <= l] <= 0, l = 3^-k, which every positive martingale must satisfy (Lemma 2)."""
import numpy as np

KP, KM, Q = 3.0, 1.0, 3.0

def extrema_law(T, n):
    """Law of (i, j) with L = Q^-i, H = Q^j, over at most n jumps."""
    s = KP + KM
    walk, w, law = {(0, 0, 0): 1.0}, np.exp(-s * T), {}
    for k in range(n + 1):
        for (x, lo, hi), v in walk.items():
            law[hi, -lo] = law.get((hi, -lo), 0) + w * v
        w *= s * T / (k + 1)
        new = {}
        for (x, lo, hi), v in walk.items():
            for d, p in ((1, KP / s), (-1, KM / s)):
                t = (x + d, min(lo, x + d), max(hi, x + d))
                new[t] = new.get(t, 0) + v * p
        walk = new
    return law

for T, n in ((0.25, 60), (0.5, 38), (1.0, 46), (2.0, 56)):
    law = extrema_law(T, n)
    rho = lambda c: (c[0] + c[1]) * np.log(Q) / (Q ** c[1] - Q ** -c[0])
    budget = sum(Q ** j * p for (i, j), p in law.items()) - 1
    U = -sum(j * np.log(Q) * p for (i, j), p in law.items())
    r = {(0, 0): 0.0}
    for c in sorted((c for c in law if c != (0, 0)), key=lambda c: -rho(c)):
        cost = (Q ** c[1] - Q ** -c[0]) * law[c]
        r[c] = min(1.0, max(budget, 0) / cost)
        budget -= cost
        U += r[c] * rho(c) * cost
    def excess(k):
        return sum(p * (r[c] * Q ** -c[0] + (1 - r[c]) * Q ** c[1] - Q ** -k) for c, p in law.items() if c[0] >= k)
    k = next(k for k in range(1, n) if excess(k) > 0)
    print(f"T={T}: U_ext={U:.5f}, first violated level k={k}, excess={excess(k):.2e}")
