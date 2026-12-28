"""Exact rational checks for risky stochastic knapsack. Sizes are multiples of 1/G, size G+1 means 'larger than the capacity'.
1. A six-item instance whose adaptivity gap is above 2.
2. Random instances with extreme values and tiny fit probabilities: ADAPT <= (1+1/e) Phi(1) and ADAPT/ALG <= 4.207."""
from fractions import Fraction as F
from functools import lru_cache
import random

def adapt(items, G):
    n = len(items)
    @lru_cache(None)
    def f(mask, used):                      # value of continuing optimally, everything inserted so far fits
        best = sum((items[i][0] for i in range(n) if mask >> i & 1), F(0))
        for i in range(n):
            if not mask >> i & 1:
                e = sum((p * f(mask | 1 << i, used + s) for s, p in items[i][1].items() if used + s <= G and p), F(0))
                best = max(best, e)
        return best
    return f(0, 0)

def alg(items, G):
    best = F(0)
    for mask in range(1, 1 << len(items)):
        law, val = {0: F(1)}, F(0)
        for i, (v, d) in enumerate(items):
            if mask >> i & 1:
                val += v; new = {}
                for a, pa in law.items():
                    for s, p in d.items():
                        if a + s <= G: new[a + s] = new.get(a + s, F(0)) + pa * p
                law = new
        best = max(best, val * sum(law.values()))
    return best

def phi1(items, G):
    L = []
    for v, d in items:
        w = v * sum((p for s, p in d.items() if s <= G), F(0)); mu = sum((p * F(min(s, G), G) for s, p in d.items()), F(0))
        L.append((w, mu))
    tot, cap = sum((w for w, m in L if m == 0), F(0)), F(1)
    for w, m in sorted((x for x in L if x[1] > 0), key=lambda x: x[0] / x[1], reverse=True):
        x = min(F(1), cap / m); tot += w * x; cap -= m * x
        if cap == 0: break
    return tot

def norm(v, d):
    t = sum(d.values()); return (F(v), {s: F(p, t) for s, p in d.items() if p})

inst = [norm(F(73798, 10**5), {0: 30565, 1: 29248, 12: 40187}),
        norm(F(49598, 10**5), {1: 67995, 2: 64, 3: 2873, 6: 171, 8: 786, 11: 28101, 13: 9}),
        norm(F(73720, 10**5), {0: 4817, 1: 55035, 12: 40149}),
        norm(F(48764, 10**5), {2: 299, 3: 73936, 8: 25765}),
        norm(F(41792, 10**5), {4: 77, 5: 99923}),
        norm(F(49586, 10**5), {2: 70935, 10: 29065})]
a, b, ph = adapt(inst, 12), alg(inst, 12), phi1(inst, 12)
print("six items: ADAPT/ALG = %.6f, ADAPT/Phi = %.6f, ALG/Phi = %.6f" % (a / b, a / ph, b / ph))
assert a / b > F(21, 10)

UP = F(13678794412, 10**10)                 # just below 1 + 1/e = 1.36787944117...
rng = random.Random(1); worst = F(0); wg = F(0)
for trial in range(1500):
    n, G = rng.choice([(3, 2), (3, 4), (4, 4)]); items = []
    for _ in range(n):
        d = {s: rng.randint(0, 9) * 10 ** rng.choice([0, 0, 2, 6]) for s in rng.sample(range(G + 1), 2)}
        d[G + 1] = rng.choice([0, 1, 10**3, 10**9, 10**15]); d[rng.randint(0, G)] = d.get(rng.randint(0, G), 0) or 1
        fit = F(sum(p for s, p in d.items() if s <= G), sum(d.values()))
        items.append(norm(F(rng.randint(1, 9)) / rng.choice([F(1), fit]), d))
    A, B, P = adapt(items, G), alg(items, G), phi1(items, G)
    assert A <= UP * P and A <= F(4207, 1000) * B, (items, float(A / P), float(A / B))
    worst = max(worst, A / P); wg = max(wg, A / B)
print("1500 extreme instances: max ADAPT/Phi = %.6f (bound 1.367879), max ADAPT/ALG = %.6f (bound 4.207)" % (worst, wg))
