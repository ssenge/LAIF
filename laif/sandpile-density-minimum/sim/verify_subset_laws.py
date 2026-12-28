"""Exact check of the general theorem for 'a uniform k-subset of the edges receives a particle' on regular graphs: theta = (k-1)/(d-1), deficit <= theta * abelian deficit.
Second part: is V_a(p) nonincreasing in p (observation only)?"""
from fractions import Fraction as F
from itertools import combinations
import random, sys, time, verify_core as vc
from bundle import law as plaw
def klaw(k):
    def law(A, s, P, v):
        n = len(s); ends = [u for u in range(n) for _ in range(A[v][u])] + [n] * s[v]; S = list(combinations(ends, k)); out = {}
        for B in S: c = tuple(sum(u == w for w in B) - k * (u == v) for u in range(n)); out[c] = out.get(c, 0) + F(1, len(S))
        return list(out.items())
    return law
for name, A, s in [("K4", [[0,1,1],[1,0,1],[1,1,0]], [1]*3), ("square, d=4", [[0,1,0,1],[1,0,1,0],[0,1,0,1],[1,0,1,0]], [2]*4), ("multi, d=4", [[0,3],[3,0]], [1,1]), ("K4 minus, d=4", [[0,2,1],[2,0,1],[1,1,0]], [1,1,2])]:
    n = len(s); d = [sum(a) + b for a, b in zip(A, s)]; D = d[0]; un = [F(1, n)] * n; vc.law = plaw; one = sum(vc.defv(vc.model(A, s, [F(1)] * n, un)[0], d))
    for k in range(1, D):
        vc.law = klaw(k); x = sum(vc.defv(vc.model(A, s, [F(k, D)] * n, un)[0], d)); th = F(k - 1, D - 1); assert x <= th * one and x < one
        print(name, "k", k, "deficit", float(x), "bound", float(th * one), flush=True)
seed, lim = (int(sys.argv[1]), float(sys.argv[2])) if len(sys.argv) > 2 else (2, 5)   # usage: [seed] [seconds of random cases], default 5 seconds
vc.law = plaw; random.seed(seed); T = time.time(); c = up = 0
while time.time() - T < lim:
    n = random.choice((2, 3)); A = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i): A[i][j] = A[j][i] = random.randint(0, 6 - 2 * n + 1)
    s = [random.randint(0, 2) for _ in range(n)]; seen = {v for v in range(n) if s[v]}
    for _ in range(n): seen |= {u for v in seen for u in range(n) if A[v][u]}
    if len(seen) < n: continue
    da = sum(A[-1]) + s[-1]; V = [vc.model(A, s, [F(i, 5)] * n, [F(1, n)] * n, weight=lambda h, v: (h[v] - da) * (v == n - 1))[1][-1] for i in range(1, 6)]; c += 1
    if any(a < b for a, b in zip(V, V[1:])): up += 1; up < 4 and print("V_a not monotone", A, s, list(map(float, V)))
print("V_a monotone in", c - up, "of", c)
