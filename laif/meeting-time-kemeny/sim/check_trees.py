"""Theorem. Let a reversible continuous-time Markov chain have (a) 5 states and a tree as transition graph, or (b) 6 states
and a star with 5 leaves as transition graph. Then the mean meeting time m(x,y) of two independent copies is at most
K = sum of 1/l over the nonzero eigenvalues l of -Q.

Rates q_ij = c_ij/p_i, c_ij = c_ji > 0 on the edges, p_i > 0 (stationary law proportional to p); {x,y} = {0,1} by relabelling.
 K = NK/(P tau):  L = Laplacian of c, tau = det L without row and column 0, P = sum p_i,
                  NK = sum_{i<j} p_i p_j det(L without rows and columns i, j)       (coefficients of the char. polynomial)
 m = Nm/D:        A m = b on the unordered pairs, the equations of m multiplied by p_i p_j; D = det A, Nm by Cramer.
P, tau, D > 0, so m <= K iff R = NK D - Nm P tau >= 0. For each tree, cert_trees.txt lists squares
w (sum_a s_a x^(a/2))^2, w > 0, x = (c of the edges as listed, p0, p1, ...); subtracting them, averaged over the relabellings
that preserve the tree and {0,1}, must leave only coefficients >= 0. A line is: w, then pairs s_a a, where a is the string of
the exponents (base 36 digits). The program also checks that every labelled tree in (a), (b) is a relabelling, with {0,1}
preserved, of a listed one. Exact arithmetic, Python standard library only."""
import os, sys
from fractions import Fraction
from itertools import combinations, permutations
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
def relabel(g, edges): return frozenset(frozenset((g[i], g[j])) for i, j in edges)
def connected(n, edges):
    s = {0}
    for _ in range(n): s |= {v for e in edges if s & set(e) for v in e}
    return len(s) == n
perms = {n: [g for g in permutations(range(n)) if {g[0], g[1]} == {0, 1}] for n in (5, 6)}
sections = []
for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_trees.txt")):
    f = line.split()
    if f[0] == "tree": sections.append((int(f[1]), [tuple(map(int, e)) for e in f[2:]], []))
    else: sections[-1][2].append((Fraction(f[0]), [int(x) for x in f[1::2]], [[int(z, 36) for z in x] for x in f[2::2]]))
covered = set()
for n, edges, squares in sections:
    R, nv = polynomial(n, edges), len(edges)+n
    G = []                                       # relabellings that preserve the tree and {0,1}, acting on the variables
    for g in perms[n]:
        h = relabel(g, edges); covered.add((n, h))
        if h == relabel(range(n), edges):
            G.append([[set(e) for e in edges].index({g[i], g[j]}) for i, j in edges] + [len(edges)+g[i] for i in range(n)])
    S = {k: len(G)*v for k, v in R.items()}
    for w, s, a in squares:
        assert w > 0 and len(s) == len(a) and all(len(x) == nv for x in a)
        for y in a: assert all((u-v) % 2 == 0 for u, v in zip(y, a[0]))   # so all products are monomials
        for g in G:
            for s1, a1 in zip(s, a):
                for s2, a2 in zip(s, a):
                    k = sum((a1[i]+a2[i])//2 << (B*g[i]) for i in range(nv)); S[k] = S.get(k, 0) - w*s1*s2
    bad = sum(v < 0 for v in S.values())
    print(n, "states, edges", *(f"{i}{j}" for i, j in edges), ":", len(R), "monomials,", sum(v < 0 for v in R.values()),
          "negative;", len(squares), "squares,", len(G), "symmetries;", bad, "negative left", flush=True)
    if bad: sys.exit("NOT VERIFIED")
trees = [t for t in combinations(combinations(range(5), 2), 4) if connected(5, t)]
assert len(trees) == 125 and all((5, relabel(range(5), t)) in covered for t in trees)
assert all((6, frozenset(frozenset((z, i)) for i in range(6) if i != z)) in covered for z in range(6))
print("VERIFIED: m(x,y) <= K for all trees with 5 states and all stars with 5 leaves, any rates and masses")
