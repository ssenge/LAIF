"""Exact values (fractions) of the times tau_k with k walks for small chains, against Theorems 3, 4, 7 and Proposition 5."""
import random
from fractions import Fraction as F
from itertools import combinations

def solve(A, b):
    n = len(A); M = [r[:] + [v] for r, v in zip(A, b)]
    for i in range(n):
        p = next(j for j in range(i, n) if M[j][i] != 0); M[i], M[p] = M[p], M[i]
        M[i] = [v / M[i][i] for v in M[i]]
        for j in range(n):
            if j != i and M[j][i] != 0:
                f = M[j][i]; M[j] = [a - f * c for a, c in zip(M[j], M[i])]
    return [r[-1] for r in M]

def hit(c, pi, z):
    n = len(pi); V = [x for x in range(n) if x != z]
    A = [[(sum(c[x]) if x == y else -c[x][y]) for y in V] for x in V]
    h = dict(zip(V, solve(A, [pi[x] for x in V]))); h[z] = F(0); return h

def tau(c, pi):
    "mean time with k walks, k = n..2: occupation times of the occupied set, level by level"
    n = len(pi); enter = {frozenset(range(n)): F(1)}; out = {}
    for k in range(n, 1, -1):
        L = [frozenset(s) for s in combinations(range(n), k)]; ix = {s: i for i, s in enumerate(L)}
        A = [[F(0)] * len(L) for _ in L]; down = []
        for s in L:
            for x in s:
                for y in range(n):
                    q = c[x][y] / pi[x]
                    if y == x or q == 0: continue
                    A[ix[s]][ix[s]] += q
                    if y in s: down.append((s, s - {x}, q))
                    else: A[ix[s - {x} | {y}]][ix[s]] -= q
        g = solve(A, [enter.get(s, F(0)) for s in L]); out[k] = sum(g); enter = {}
        for s, t, q in down: enter[t] = enter.get(t, F(0)) + g[ix[s]] * q
        assert sum(enter.values()) == 1
    return out

rnd = random.Random(5)
for rep in range(60):
    n = 2 + rep % 4; w = [F(rnd.choice([1, 1, 2, 5, 30])) for _ in range(n)]; pi = [v / sum(w) for v in w]
    c = [[F(0)] * n for _ in range(n)]                                    # Theorem 3
    for i in range(n - 1): c[i][i + 1] = c[i + 1][i] = F(1, rnd.choice([1, 2, 7, 40]))
    a, b = hit(c, pi, n - 1)[0], hit(c, pi, 0)[n - 1]; T = sum(1 / c[i][i + 1] for i in range(n - 1)); EC = sum(tau(c, pi).values())
    assert a + b == T and EC <= a * b / T <= T / 4 and (n == 2 or EC < a * b / T)
    c = [[pi[x] * pi[y] if x != y else F(0) for y in range(n)] for x in range(n)]  # Theorem 4
    T = max(1 / pi[x] + 1 / pi[y] for x in range(n) for y in range(x)); t = tau(c, pi)
    assert all(t[k] <= F(n, k * (k - 1)) <= T / (2 * k * (k - 1)) for k in t)
    if len(set(pi)) == 1: assert all(t[k] == F(n, k * (k - 1)) for k in t)
    c = [[F(0)] * n for _ in range(n)]                                    # Proposition 5
    for x in range(n):
        for y in range(x): c[x][y] = c[y][x] = F(rnd.choice([1, 1, 3, 20]), rnd.choice([1, 9]))
    H = [hit(c, pi, z) for z in range(n)]; T = max(H[y][x] + H[x][y] for x in range(n) for y in range(x))
    assert tau(c, pi)[n] <= T / (2 * n * (n - 1))
    a = [F(rnd.choice([1, 1, 2, 7, 50])) for _ in range(n)]; u = [F(1, n)] * n      # Theorem 7
    c = [[a[x] * a[y] if x != y else F(0) for y in range(n)] for x in range(n)]; A = sum(a)
    T = max((1 / a[x] + 1 / a[y]) / A for x in range(n) for y in range(x)); t = tau(c, u); EC = sum(t.values()); B = F(n - 1, 2 * n) * T
    assert EC <= B and t[2] <= T / 4 and (n == 2 or (EC == B) == (len(set(a)) == 1))
    c = [[a[x + y] if x * y == 0 and x != y else F(0) for y in range(n)] for x in range(n)]  # star graph with centre 0
    T = max([1 / a[x] + (1 / a[y] if y else 0) for x in range(1, n) for y in range(x)]); t = tau(c, u)
    assert sum(t.values()) <= F(n - 1, 2 * n) * T and t[2] <= T / 4
print("all checks passed")
