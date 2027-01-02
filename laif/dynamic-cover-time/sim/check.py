"""Numerical checks for proofs/PROOFS.md (numbering as there). Runs in under a minute on one core."""
import math
import numpy as np

rng = np.random.default_rng(451)

def graph(n, sizes, ells):
    """Graph G: vertex 0 = h, clique body B joined to h, legs (path of length ell_i, then clique C_i)."""
    edges, v, legs = [], 1, []
    for s, l in zip(sizes, ells):
        prev = 0
        for _ in range(l - 1):
            edges.append((prev, v)); prev = v; v += 1
        C = list(range(v, v + s)); v += s
        edges.append((prev, C[0]))
        edges += [(a, b) for a in C for b in C if a < b]
        legs.append(C)
    B = list(range(v, n)); b = len(B)
    edges += [(0, x) for x in B] + [(x, y) for x in B for y in B if x < y]
    deg = np.bincount(np.array(edges).ravel(), minlength=n)
    d = deg.max()
    assert d == deg[0] == b + len(sizes)
    P = np.zeros((n, n))
    for x, y in edges:
        P[x, y] = P[y, x] = 1 / (2 * d)
    P[np.diag_indices(n)] = 1 - P.sum(1)
    assert P.diagonal().min() >= 0.5 - 1e-12 and np.allclose(P.sum(0), 1)
    return P, d, b, legs

def hit_times(P, y):
    keep = np.arange(len(P)) != y
    r = np.zeros(len(P))
    r[keep] = np.linalg.solve(np.eye(keep.sum()) - P[np.ix_(keep, keep)], np.ones(keep.sum()))
    return r

def prob_before(P, a, z):
    """P_x(hit a before z), one step from z."""
    keep = np.array([x for x in range(len(P)) if x not in (a, z)])
    f = np.zeros(len(P)); f[a] = 1
    f[keep] = np.linalg.solve(np.eye(len(keep)) - P[np.ix_(keep, keep)], P[keep, a])
    return P[z] @ f

# (1) static facts: entry probability, mean excursion, hitting time of h, commute time
n, sizes, ells = 400, [50, 25, 12, 6], [12, 8, 6, 5]
P, d, b, legs = graph(n, sizes, ells)
Th = hit_times(P, 0)
assert abs(1 + P[0] @ Th - n) < 1e-6
for C, s, l in zip(legs, sizes, ells):
    assert abs(prob_before(P, C[0], 0) - 1 / (2 * d * l)) < 1e-12
    assert Th[C].max() <= 2 * d * (1 + l * (s + l)) + 1e-6
    assert abs((hit_times(P, C[0])[0] + Th[C[0]]) / (2 * d * l * n) - 1) < 1e-8
print("1 static facts ok")

# (2) clique cover before reaching h fails with probability <= sum 1/(r l)
def clique_fail(s, l):
    # r unvisited; states c (at c_i) and o (other visited vertex). Rates in units of 1/(2d).
    fc = 0.0; fo = 0.0                       # r = 0: covered
    for r in range(1, s):
        v = s - 1 - r                        # visited vertices other than c_i
        # c: v to o, r to new (state o, r-1), 1/l to h; o: 1 to c, r to new
        a = np.array([[v + r + 1 / l, -v], [-1, 1 + r]], float)
        fc, fo = np.linalg.solve(a, [r * fo + 1 / l, r * fo])
    return fc
for s in (2, 10, 100, 1000):
    for l in (3, 10, 50):
        assert clique_fail(s, l) <= sum(1 / (r * l) for r in range(1, s)) + 1e-12
print("2 clique cover ok; s=1000, l=50:", round(clique_fail(1000, 50), 4))

# (3) constant C1 and the bound on P(J > x) in the occupancy model (one clump given away)
C1 = sum(x * math.exp(1 - x / math.sqrt(x + 1)) for x in range(1, 5000))
m, trials = 400, 20000
p_hit = 1 - (np.arange(1, m + 1) + 1.0) ** -0.5   # entry by N0 excursions, Poisson version
miss = np.sort(np.where(rng.random((trials, m)) >= p_hit, np.arange(1, m + 1), m + 1), axis=1)
J = miss[:, 1]                                     # the first missed clump is given away
for x in range(1, 60):
    bd = min(1, x * math.exp(1 - x / math.sqrt(x + 1)))
    assert (J > x).mean() <= bd + 4 * math.sqrt(bd / trials) + 1e-3
assert J.mean() <= 1 + C1
print("3 C1 = %.1f, E J measured %.2f" % (C1, J.mean()))

# (4) missed set is uniform among sets of its size avoiding the start: exact, all relabellings, 5-cycle
from itertools import permutations
from collections import Counter
path = [2, 3, 3]                                   # canonical path; relabelling must send 2 to x = 0
cnt = Counter(frozenset(s[v] for v in range(5) if v not in path)
              for s in permutations(range(5)) if s[2] == 0)
assert len(cnt) == math.comb(4, 3) and len(set(cnt.values())) == 1
print("4 uniform missed set ok")

# (5) lazy cycle: range bounds used in Theorem 2
T, tr = 2000, 4000
S = np.cumsum(rng.choice([-1, 0, 0, 1], size=(tr, T)), axis=1)
mx = np.abs(S).max(1); r = np.maximum(S.max(1), 0) - np.minimum(S.min(1), 0)
assert r.mean() <= 3 * math.sqrt(T)
for a in (60, 80, 100, 120):
    bd = 2 * math.exp(-a * a / T)
    assert (mx >= a).mean() <= bd + 4 * math.sqrt(bd / tr)
n = 30
Pc = np.eye(n) / 2 + (np.roll(np.eye(n), 1, 0) + np.roll(np.eye(n), -1, 0)) / 4
cov = []
for _ in range(1500):
    x, seen, t = 0, {0}, 0
    while len(seen) < n:
        x = (x + rng.choice((-1, 0, 0, 1))) % n; seen.add(x); t += 1
    cov.append(t)
assert abs(np.mean(cov) - n * (n - 1)) < 5 * np.std(cov) / math.sqrt(1500)
print("5 cycle ok: cover", round(np.mean(cov)), "vs", n * (n - 1))

# (6) illustration: static excursions against phases, in units of 2dL excursions, as log2 n grows
def static(m):   # entry rates log2(i+1) per unit
    return (rng.exponential(1, (4000, m)) / np.log2(np.arange(1, m + 1) + 1)).max(1).mean()
def phases(lg):
    m, left, k = lg // 2, lg, 0
    while True:
        k += 1
        missed = np.flatnonzero(rng.random(m) < (np.arange(1, m + 1) + 1.0) ** -0.5)
        if not len(missed): return k
        frac = sum(2.0 ** -(i + 3) for i in missed)  # body counted as visited
        left += math.log2(frac)
        if left < 0: return k
stat, dyn = [], []
for lg in (32, 128, 512, 2048):
    stat.append(static(lg // 2)); dyn.append(np.mean([phases(lg) for _ in range(200)]) / 4)
    print("6 log2 n=%d static %.2f dynamic(/4) %.2f" % (lg, stat[-1], dyn[-1]))
assert stat[-1] < 2 * stat[0] and dyn[-1] > 10 * dyn[0]
