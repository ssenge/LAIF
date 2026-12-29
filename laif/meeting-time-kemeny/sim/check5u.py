"""Theorem. For every irreducible reversible continuous-time Markov chain with 5 states and uniform stationary law, the mean
meeting time m(x,y) of two independent copies is at most K = sum of 1/l over the nonzero eigenvalues l of -Q.

Rates q_ij = c_ij = c_ji >= 0 (all p_i = 1). By relabelling, {x,y} = {0,1}.
 K = NK/(P tau):  L = Laplacian of c, tau = det L without row and column 0, P = sum p_i,
                  NK = sum_{i<j} p_i p_j det(L without rows and columns i, j)       (coefficients of the char. polynomial)
 m = Nm/D:        A m = b on the 10 unordered pairs; D = det A, Nm by Cramer.
For a connected graph P, tau, D > 0, so m <= K iff R = NK D - Nm P tau >= 0. All coefficients of R are positive.
Integer arithmetic, Python standard library only."""
import sys
from itertools import combinations
if not __debug__: sys.exit("run without -O: the assertions are part of the proof")
B = 6                                            # a monomial is an integer with B bits for each exponent
def add(a, b, s=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + s*v
        if not r[k]: del r[k]
    return r
def mul(a, b):
    r = {}; get = r.get
    for k, v in a.items():
        for l, w in b.items(): r[k+l] = get(k+l, 0) + v*w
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
def polynomial(n, edges, unit_masses=False):
    """R = NK D - Nm P tau for the pair {0,1}; variables: c of the edges in the given order, then p0, p1, ..."""
    c, pairs = {}, list(combinations(range(n), 2))
    for k, (i, j) in enumerate(edges): c[i, j] = c[j, i] = {1 << (B*k): 1}
    p = [{0: 1} if unit_masses else {1 << (B*(len(edges)+i)): 1} for i in range(n)]
    P, L = {}, [[{} for _ in range(n)] for _ in range(n)]
    for i in range(n):
        P = add(P, p[i])
        for j in range(n):
            if (i, j) in c: L[i][j] = add({}, c[i, j], -1); L[i][i] = add(L[i][i], c[i, j])
    tau, NK = det(minor(L, [0])), {}
    for i, j in pairs: NK = add(NK, mul(mul(p[i], p[j]), det(minor(L, [i, j]))))
    rows = []                                    # one equation for each unordered pair
    for i, j in pairs:
        r = {}
        for u, v in ((i, j), (j, i)):            # u jumps to k, v stays; m = 0 when they meet
            for k in range(n):
                if (u, k) in c:
                    w = mul(p[v], c[u, k]); r[i, j] = add(r.get((i, j), {}), w)
                    if k != v: q = (min(k, v), max(k, v)); r[q] = add(r.get(q, {}), w, -1)
        rows.append(((i, j), r))
    rows.sort(key=lambda t: len(t[1]))           # sparse rows first; the same order for the columns
    order = [t[0] for t in rows]; z = order.index((0, 1))
    A = [[r.get(q, {}) for q in order] for _, r in rows]
    b = [mul(p[i], p[j]) for i, j in order]
    D, Nm = det(A), det([a[:z] + [b[k]] + a[z+1:] for k, a in enumerate(A)])
    assert P and tau and D and all(v > 0 for f in (P, tau, D) for v in f.values())
    return add(mul(NK, D), mul(Nm, mul(P, tau)), -1)
R = polynomial(5, list(combinations(range(5), 2)), True)
print("R:", len(R), "monomials, smallest coefficient", min(R.values()), ", largest", max(R.values()))
assert min(R.values()) > 0
print("VERIFIED: m(x,y) <= K for every irreducible reversible chain with 5 states and uniform stationary law")
