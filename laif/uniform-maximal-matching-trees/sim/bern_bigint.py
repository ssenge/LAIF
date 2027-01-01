"""Certificate of Lemma 1 with arbitrary precision integers (dictionary polynomials), plus the cross ratio
inequality at random rational points, including the rank-one limit tau = 1."""
import itertools, numpy as np
from fractions import Fraction as F
NV = 10
def mono(i): e = [0] * NV; e[i] = 1; return {tuple(e): 1}
def C(c): return {(0,) * NV: c} if c else {}
def add(p, q, s=1):
    r = dict(p)
    for k, v in q.items(): r[k] = r.get(k, 0) + s * v
    return {k: v for k, v in r.items() if v}
def mul(p, q):
    r = {}
    for a, u in p.items():
        for b, v in q.items():
            k = tuple(x + y for x, y in zip(a, b)); r[k] = r.get(k, 0) + u * v
    return {k: v for k, v in r.items() if v}
def mat(j):
    r, t = mono(2 * j), mono(2 * j + 1); omt = add(C(1), t, -1)
    mid = t if j == 0 else add(mul(add(C(1), r, -1), omt), t)
    return [[{}, omt, {}], [omt, mid, mul(r, omt)], [omt, mid, {}]]
def mm(A, B):
    return [[add(add(mul(A[i][0], B[0][k]), mul(A[i][1], B[1][k])), mul(A[i][2], B[2][k])) for k in range(3)] for i in range(3)]
P = mat(0)
for j in range(1, 5): P = mm(P, mat(j))
assert all(max(e) <= 1 for row in P for p in row for e in p)   # multilinear
def bern_min(p):
    a = np.zeros((3,) * NV, dtype=object)
    for k, v in p.items(): a[k] = v
    # degree-2 power -> Bernstein (times 2): b0 = 2c0, b1 = 2c0 + c1, b2 = 2(c0+c1+c2)
    for ax in range(NV):
        a = np.moveaxis(a, ax, 0)
        a = np.stack([2 * a[0], 2 * a[0] + a[1], 2 * (a[0] + a[1] + a[2])])
        a = np.moveaxis(a, 0, ax)
    return min(a.flat), max(abs(v) for v in p.values())
worst = None; big = 0
for i, j, k, l in itertools.product(range(3), repeat=4):
    if i == j or k == l: continue
    poly = add(mul(mul(C(2), P[i][l]), P[j][k]), mul(P[i][k], P[j][l]), -1)
    if not poly: continue
    mn, mx = bern_min(poly); big = max(big, mx)
    assert mn >= 0, (i, j, k, l, mn)
print('Bernstein: all 36 quadruples nonnegative; max |coef| =', big)
# exact rational check on a grid incl. endpoints (tau=1 -> rank one)
def N(s_omt, r, t):  # (1-t) N with (1-t)sig = s_omt
    return [[0, 1 - t, 0], [1 - t, s_omt, r * (1 - t)], [1 - t, s_omt, 0]]
def Mul(A, B): return [[sum(A[i][m] * B[m][k] for m in range(3)) for k in range(3)] for i in range(3)]
grid = [F(0), F(1, 2), F(1)]
import random; random.seed(1); mx = F(0)
for _ in range(20000):
    Pm = None
    for j in range(5):
        r, t = random.choice(grid + [F(random.randint(0, 99), 99)]), random.choice(grid + [F(random.randint(0, 99), 99)])
        s = t if j == 0 else (1 - r) * (1 - t) + t
        Mj = N(s, r, t); Pm = Mj if Pm is None else Mul(Pm, Mj)
    for i, jj, k, l in itertools.product(range(3), repeat=4):
        assert Pm[i][k] * Pm[jj][l] <= 2 * Pm[i][l] * Pm[jj][k]
        if Pm[i][l] * Pm[jj][k] > 0: mx = max(mx, F(Pm[i][k] * Pm[jj][l], Pm[i][l] * Pm[jj][k]))
print('exact grid: max cross ratio', mx)
