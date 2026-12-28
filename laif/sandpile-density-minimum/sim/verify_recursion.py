"""Exact checks of the vertex-removal recursion (PROOF.md, Section 5). Vertex a = last index, so the order 'smallest first' topples a only when the rest is stable."""
from fractions import Fraction as F
import random, sys, time
from verify_core import model, solve, defv
def green(A, s):
    n = len(s); L = [{u: F(sum(A[v]) + s[v] if u == v else -A[v][u]) for u in range(n) if u == v or A[v][u]} for v in range(n)]
    return solve(L, [[F(i == j) for j in range(n)] for i in range(n)])
def check(A, s, p):
    n = len(s); a = n - 1; u_ = lambda k: [F(1, k)] * k; g = green(A, s); da = sum(A[a]) + s[a]
    mu, X = model(A, s, [p] * n, u_(n)); exc = [x / (2 * p) for x in X]; m1, X1 = model(A, s, [F(1)] * n, u_(n))
    assert all(e >= x / 2 for e, x in zip(exc, X1))                                  # Exc_x(p) >= Exc_x(1) for every x
    d = [sum(A[v]) + s[v] for v in range(n)]; d1 = sum(defv(m1, d)); dp = sum(defv(mu, d)); assert dp <= p * d1
    B = [r[:a] for r in A[:a]]; t = [s[v] + A[v][a] for v in range(a)]; gI = green(B, t); muI, XI = model(B, t, [p] * a, u_(a))
    V = model(A, s, [p] * n, u_(n), weight=lambda h, v: (h[v] - da) * (v == a))[1][a]
    ends = [v for v in range(a) for _ in range(A[a][v])]
    pairs = sum(gI[ends[i]][ends[j]] for i in range(len(ends)) for j in range(i))
    assert exc[a] == g[a][a] * (pairs + sum(XI[v] for v in ends) / (2 * p)) + V and (p < 1 or V == 0)
    for z in random.sample(sorted(muI), min(2, len(muI))):                           # occupation law of the rest at the topplings of a
        assert model(A, s, [p] * n, u_(n), weight=lambda h, v: v == a and h[:a] == z)[1][a] == g[a][a] / p * muI[z]
    return dp / (p * d1) if d1 else None, V
seed, lim = (int(sys.argv[1]), float(sys.argv[2])) if len(sys.argv) > 2 else (1, 5)   # usage: [seed] [seconds of random cases], default 5 seconds
random.seed(seed); T = time.time(); c = 0
while time.time() - T < lim:
    n = random.choice((2, 2, 3, 3, 4)); A = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i): A[i][j] = A[j][i] = random.randint(0, {2: 3, 3: 2, 4: 1}[n])
    s = [random.randint(0, 2 if n < 4 else 1) for _ in range(n)]; seen = {v for v in range(n) if s[v]}
    for _ in range(n): seen |= {u for v in seen for u in range(n) if A[v][u]}
    if len(seen) < n or n == 4 and sum(map(sum, A)) > 8: continue
    p = random.choice((F(1, 2), F(2, 3), F(1))); r = check(A, s, p); c += 1
    if c <= 8: print(A, s, p, "deficit(p)/(p deficit(1)) =", r[0], "V_a =", r[1], flush=True)
print("cases", c, "ALL ASSERTS PASSED")
