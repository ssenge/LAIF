"""Cross-checks for PROOF.md (floating point and small enumeration; never part of a proof)."""
from itertools import product, permutations
from math import sqrt, exp, log, cosh, sinh, tanh, comb
import random

# 1. Excursion words: number with half-length m is Catalan(m-1); sum of lam^m = (1-sqrt(1-4lam))/2.
def excursions(m):
    n = 0
    for w in product((1, -1), repeat=2 * m):
        h, ok = 0, True
        for i, s in enumerate(w):
            h += s
            if h >= 0 and i < 2 * m - 1: ok = False; break
        n += ok and h == 0
    return n
for m in range(1, 8): assert excursions(m) == comb(2 * m - 2, m - 1) // m
lam = 2 / 9; w = (1 - sqrt(1 - 4 * lam)) / 2; R = 1 / (1 - w)
assert abs(w - 1 / 3) < 1e-12 and abs(sqrt(2 * lam) * R - 1) < 1e-12
print("threshold 2/9: w", w, "R", R, "constant", 1 / sqrt(lam))

# 2. Words in U,D,V without the factor DU: series against 1/(1-2s-lam+s^2).
lam = .1; s = sqrt(2 * lam); a = [s, s, lam]; tot = 1 + sum(a)   # a = weight by last letter U,D,V
for _ in range(4000):
    a = [s * (a[0] + a[2]), s * sum(a), lam * sum(a)]; tot += sum(a)
assert abs(tot - 1 / (1 - 2 * s - lam + s * s)) < 1e-9

# 3. Peeling lemma on random stacked triangulations (planar): parents <= 2, rest degree <= 18.
def peel(n, seed, C=19):
    rnd = random.Random(seed); adj = {i: set() for i in range(n)}; F = [(0, 1, 2), (0, 1, 2)]
    def e(x, y): adj[x].add(y); adj[y].add(x)
    e(0, 1); e(1, 2); e(0, 2)
    for v in range(3, n):
        i = min(rnd.randrange(len(F)) for _ in range(3)); x, y, z = F.pop(i)
        for p in (x, y, z): e(v, p)
        F[:0] = [(x, y, v)]; F += [(y, z, v), (x, z, v)]
    rest = {i: 0 for i in range(n)}; top = max(map(len, adj.values())); worst = 0
    while adj:
        v = next(v for v in adj if len(adj[v]) < C and sum(len(adj[x]) >= C for x in adj[v]) <= 2)
        big = [x for x in adj[v] if len(adj[x]) >= C]; worst = max(worst, len(big))
        for x in adj[v]:
            if len(adj[x]) < C: rest[x] += 1; rest[v] += 1
            adj[x].discard(v)
        del adj[v]
    return top, worst, max(rest.values())
for sd in range(4):
    r = peel(1500, sd); print("peel: max degree, parents, rest degree", r); assert r[1] <= 2 and r[2] <= 18

# 4. Alternating chain: sum of correlations = exp(x+y)/cosh(x-y).
for x, y in ((.3, .9), (.5, .5), (0, 1)):
    c = [1.0]; tot = 1.0; p = 1.0; pp = 1.0
    for i in range(400):
        p *= tanh(x if i % 2 else y); pp *= tanh(y if i % 2 else x); tot += p + pp
    assert abs(tot - exp(x + y) / cosh(x - y)) < 1e-9

# 5. Nested-bundle recursion (lower bound sqrt e): transfer matrix at q = 10^5 against v -> lam e^v.
def D(s, K, u):
    def lz(h):
        a = b = 1.0; a = exp(h); b = exp(-h); L = 0.0
        for _ in range(s - 1):
            a, b = exp(h) * (exp(u) * a + exp(-u) * b), exp(-h) * (exp(-u) * a + exp(u) * b)
            m = a + b; L += log(m); a /= m; b /= m
        return L + log(a + b)
    return K + .5 * (lz(2 * K) - lz(0))
for lam in (.30, .36, .38):
    q = 10**5; K = sqrt(lam / q); u = v = 0.0
    for _ in range(6): u = D(q // 2, K, u); v = lam * exp(v)
    print("lam", lam, "exact 2u", 2 * u, "limit v", v)

# 6. Brute force: SAW bound for Ising correlations on K_{2,4} plus a path.
E = [(a, b) for a in (0, 1) for b in range(2, 6)] + [(2, 3), (3, 4)]; n = 6; K = .3; t = tanh(K)
N = {i: [y for x, y in E if x == i] + [x for x, y in E if y == i] for i in range(n)}
Z = 0; c = [[0] * n for _ in range(n)]
for sg in product((1, -1), repeat=n):
    W = exp(K * sum(sg[x] * sg[y] for x, y in E)); Z += W
    for i in range(n):
        for j in range(n): c[i][j] += W * sg[i] * sg[j]
def saw(x, y, seen): return 1.0 if x == y else sum(t * saw(z, y, seen | {z}) for z in N[x] if z not in seen)
assert all(c[i][j] / Z <= saw(i, j, {i}) + 1e-12 for i in range(n) for j in range(n))
print("all checks passed")
