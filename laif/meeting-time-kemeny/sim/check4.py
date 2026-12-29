"""Theorem. For every irreducible reversible continuous-time Markov chain with 4 states, the mean meeting time m(x,y) of
two independent copies is at most K = sum of 1/l over the nonzero eigenvalues l of -Q.

Rates q_ij = c_ij/p_i, c_ij = c_ji >= 0, p_i > 0 (stationary law proportional to p). By relabelling, {x,y} = {0,1}.
 K = NK/(P tau):  L = Laplacian of c, tau = det L without row and column 0, P = sum p_i,
                  NK = sum_{i<j} p_i p_j det(L without rows and columns i, j)       (coefficients of the char. polynomial)
 m = Nm/D:        A m = b on the 6 unordered pairs, the equations of m multiplied by p_i p_j; D = det A, Nm by Cramer.
For a connected graph P, tau, D > 0, so m <= K iff R = NK D - Nm P tau >= 0. The certificate (cert4.txt) lists squares
 w (sum_a s_a x^(a/2))^2, w > 0, x = (c01,c02,c03,c12,c13,c23,p0,p1,p2,p3); subtracting them, averaged over the
4 relabellings that preserve {0,1}, must leave only coefficients >= 0. Integer arithmetic, Python standard library only.
A line is: w, then pairs s_a a, where a is the string of the 10 exponents (base 36 digits)."""
import sys, os
from itertools import combinations
if not __debug__: sys.exit("run without -O: the assertions are part of the proof")
n, B = 4, 6                                      # a monomial is an integer with B bits for each exponent
edges = list(combinations(range(n), 2)); nv = len(edges) + n
var = lambda k: {1 << (B*k): 1}
def add(a, b, s=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + s*v
        if not r[k]: del r[k]
    return r
def mul(a, b):
    r = {}
    for k, v in a.items():
        for l, w in b.items(): r[k+l] = r.get(k+l, 0) + v*w
    return {k: v for k, v in r.items() if v}
def det(M):                                      # expansion along rows, minors stored by their set of columns
    memo = {(): {0: 1}}
    def d(cols):
        if cols not in memo:
            s, row = {}, M[len(M)-len(cols)]
            for t, q in enumerate(cols):
                if row[q]: s = add(s, mul(row[q], d(cols[:t]+cols[t+1:])), (-1)**t)
            memo[cols] = s
        return memo[cols]
    return d(tuple(range(len(M))))
def minor(M, out): return [[M[i][j] for j in range(len(M)) if j not in out] for i in range(len(M)) if i not in out]
c = {}
for k, (i, j) in enumerate(edges): c[i, j] = c[j, i] = var(k)
p = [var(len(edges)+i) for i in range(n)]
P, L = {}, [[{} for _ in range(n)] for _ in range(n)]
for i in range(n):
    P = add(P, p[i])
    for j in range(n):
        if i != j: L[i][j] = add({}, c[i, j], -1); L[i][i] = add(L[i][i], c[i, j])
tau, NK = det(minor(L, [0])), {}
for i, j in edges: NK = add(NK, mul(mul(p[i], p[j]), det(minor(L, [i, j]))))
ix = {frozenset(e): k for k, e in enumerate(edges)}   # the unknowns: unordered pairs; number 0 is {0,1}
A = [[{} for _ in edges] for _ in edges]; b = [mul(p[i], p[j]) for i, j in edges]
for i, j in edges:
    r = ix[frozenset((i, j))]
    for u, v in ((i, j), (j, i)):                # u jumps to k, v stays; m = 0 when they meet
        for k in range(n):
            if k != u:
                w = mul(p[v], c[u, k]); A[r][r] = add(A[r][r], w)
                if k != v: s = ix[frozenset((k, v))]; A[r][s] = add(A[r][s], w, -1)
D, Nm = det(A), det([[b[r]] + A[r][1:] for r in range(len(A))])
R = add(mul(NK, D), mul(Nm, mul(P, tau)), -1)
assert min(P.values()) > 0 and min(tau.values()) > 0 and min(D.values()) > 0
print("R:", len(R), "monomials,", sum(v < 0 for v in R.values()), "negative coefficients")
G = []                                           # relabellings of the states that preserve {0,1}, acting on the variables
for g in ((0, 1, 2, 3), (1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2)):
    G.append([ix[frozenset((g[i], g[j]))] for i, j in edges] + [len(edges)+g[i] for i in range(n)])
S = {k: len(G)*v for k, v in R.items()}; count = 0
for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert4.txt")):
    f = line.split(); w = int(f[0]); s = [int(x) for x in f[1::2]]; a = [[int(z, 36) for z in x] for x in f[2::2]]
    assert w > 0 and len(s) == len(a) and all(len(x) == nv for x in a); count += 1
    for y in a: assert all((u-v) % 2 == 0 for u, v in zip(y, a[0]))       # so all products are monomials
    for g in G:
        for s1, a1 in zip(s, a):
            for s2, a2 in zip(s, a):
                k = sum((a1[i]+a2[i])//2 << (B*g[i]) for i in range(nv)); S[k] = S.get(k, 0) - w*s1*s2
bad = sum(v < 0 for v in S.values())
print(count, "squares subtracted,", bad, "negative coefficients left")
if bad: sys.exit("NOT VERIFIED")
print("VERIFIED: m(x,y) <= K for every irreducible reversible chain with 4 states")
