# Exact checks for the family F(t,d,r) of the README (r = 2p, d even, t >= d+1, 1 <= p <= d/4).
# Single core, < 1 minute.  Run: .conda/bin/python lb_family.py
import itertools, random, time, math
import networkx as nx
from math import comb

T0 = time.time()
CL = "ABCDZ"

def cells(t, d):
    # cell (i, j=i+s), s in J={0..d-1}; indexed by (i, s)
    return [(i, s) for i in range(t) for s in range(d)]

def build(t, d, r, x):
    """Graph G_x. x: dict/list indexed by cell number c = i*d+s. Returns graph and the array model."""
    assert d % 2 == 0 and t >= d + 1 and 1 <= r <= d // 2
    G = nx.Graph(); mult = 0
    def add(u, v):
        nonlocal mult
        assert u != v; mult += 1; G.add_edge(u, v)
    for c in CL:
        for i in range(t):
            for o in range(1, d // 2 + 1):
                add((c, i), (c, (i + o) % t))
    for i in range(t):
        for s in range(d):
            j = (i + s) % t; b = x[i * d + s]
            e = [(("A", i), ("B", (i + j) % t)), (("D", i), ("C", j))] if b else \
                [(("A", i), ("C", j)), (("B", (i + j) % t), ("D", i))]
            for u, v in e: add(u, v)
    for i in range(r): add(("Z", i), ("A", i))
    assert G.number_of_edges() == mult  # no edge was added twice: simple
    return G

def expected_edges(t, d, r): return 5 * t * d // 2 + 2 * t * d + r

def array_model(t, d, r, x):
    """Fixed adjacency arrays: class slots, then one slot per incident cell (ordered by cell index), then attachment slot.
    Returns arr[v] = list of (neighbour, designated cell or None)."""
    inc = {(c, i): [] for c in "ABCD" for i in range(t)}
    for i in range(t):
        for s in range(d):
            cell = i * d + s; j = (i + s) % t
            inc[("A", i)].append(cell); inc[("D", i)].append(cell)
            inc[("B", (i + j) % t)].append(cell); inc[("C", j)].append(cell)
    def nb(v, cell):
        c, k = v; i, s = divmod(cell, d); j = (i + s) % t; b = x[cell]
        if c == "A": return ("B", (i + j) % t) if b else ("C", j)
        if c == "B": return ("A", i) if b else ("D", i)
        if c == "C": return ("D", i) if b else ("A", i)
        if c == "D": return ("C", j) if b else ("B", (i + j) % t)
    arr = {}
    for c in CL:
        for k in range(t):
            lst = [((c, (k + o) % t), None) for o in range(1, d // 2 + 1)] + [((c, (k - o) % t), None) for o in range(1, d // 2 + 1)]
            if c != "Z": lst += [(nb((c, k), cell), cell) for cell in sorted(inc[(c, k)])]
            if c == "Z" and k < r: lst.append((("A", k), None))
            if c == "A" and k < r: lst.append((("Z", k), None))
            arr[(c, k)] = lst
    return arr

def lam(G): return nx.stoer_wagner(G)[0] if nx.is_connected(G) else 0

def lam_st(G, s, u):
    H = nx.Graph(); H.add_edges_from(G.edges(), capacity=1)
    return nx.maximum_flow_value(H.to_directed(), s, u)

nsub = 0
# ---- 1. circulant facts: lambda = d, and window bound (split cut >= d/2), exhaustive for small t
for t in range(3, 16):
    for d in range(2, t, 2):
        h = d // 2
        for m in range(1, 2 ** t - 1):
            U = [i for i in range(t) if m >> i & 1]; Us = set(U)
            cr = sum(1 for i in range(t) for o in range(1, h + 1) if ((i in Us) != (((i + o) % t) in Us)))
            assert cr >= d, (t, d, U); nsub += 1  # in fact >= d (Harary/Mader); proof only needs >= h
for t in range(5, 30):
    for d in range(2, t, 2):
        C = nx.Graph(); [C.add_edge(i, (i + o) % t) for i in range(t) for o in range(1, d // 2 + 1)]
        assert all(deg == d for _, deg in C.degree()) and nx.stoer_wagner(C)[0] == d
print("circulants ok, subsets checked:", nsub, round(time.time() - T0, 1))

# ---- 2. the family: simple, degrees, array model, exact lambda, lambda_st, table of class-union cuts
rng = random.Random(7)
cnt = 0
for d, t_list in [(4, [5, 6, 7, 8]), (6, [7, 8]), (8, [9])]:
    for t in t_list:
        N = t * d
        for p in range(1, d // 4 + 1):
            r = 2 * p
            for W in (p - 1, p + 1):
                for rep in range(2 if t * d < 60 else 1):
                    x = [0] * N
                    for k in rng.sample(range(N), W): x[k] = 1
                    G = build(t, d, r, x)
                    assert G.number_of_edges() == expected_edges(t, d, r)
                    assert min(dict(G.degree()).values()) == d  # Z_t-1 has degree exactly d
                    # degree formula, independent of x
                    inc = {v: 0 for v in G}
                    for i in range(t):
                        for s in range(d):
                            j = (i + s) % t
                            for v in [("A", i), ("D", i), ("B", (i + j) % t), ("C", j)]: inc[v] += 1
                    assert all(inc[v] == d for v in inc if v[0] != 'Z')
                    assert max(dict(G.degree()).values()) <= 2 * d + 1
                    for v in G:
                        assert G.degree(v) == d + (0 if v[0] == "Z" else inc[v]) + (1 if v[0] in "AZ" and v[1] < r else 0)
                    # array model: lists = neighbourhoods, no repeats, length = degree
                    arr = array_model(t, d, r, x)
                    for v, lst in arr.items():
                        assert len(lst) == len({u for u, _ in lst}) == G.degree(v) and {u for u, _ in lst} == set(G[v])
                    # each entry depends on one designated bit only; flipping bit c changes exactly 4 entries
                    c = rng.randrange(N); y = list(x); y[c] ^= 1
                    arr2 = array_model(t, d, r, y)
                    diff = [(v, k) for v in arr for k in range(len(arr[v])) if arr[v][k][0] != arr2[v][k][0]]
                    assert len(diff) == 4 and all(arr[v][k][1] == c for v, k in diff)
                    assert all(len(arr[v]) == len(arr2[v]) for v in arr)
                    # exact lambda
                    L = lam(G)
                    assert L == min(r, 2 * W), (t, d, r, W, L)
                    assert (L < r) == (W == p - 1)
                    if p >= 2: assert L >= 2 and nx.is_connected(G)
                    # lambda_st with s = Z_{t-1}, u = B_0
                    if p >= 2:
                        assert lam_st(G, ("Z", t - 1), ("B", 0)) == L
                    # class-union cut table (Z on side not containing A, i.e. 'S contains no Z')
                    for k in range(1, 16):
                        S = {c_ for q, c_ in enumerate("ABCD") if k >> q & 1}
                        cost = sum(1 for u, v in G.edges() if (u[0] in S) != (v[0] in S))
                        core = frozenset(S)
                        tab = {frozenset("A"): N, frozenset("B"): N, frozenset("C"): N, frozenset("D"): N,
                               frozenset("AC"): 2 * W, frozenset("BD"): 2 * W, frozenset("AB"): 2 * (N - W), frozenset("CD"): 2 * (N - W),
                               frozenset("AD"): 2 * N, frozenset("BC"): 2 * N, frozenset("ABC"): N, frozenset("ABD"): N,
                               frozenset("ACD"): N, frozenset("BCD"): N, frozenset("ABCD"): 0}[core]
                        assert cost == tab + (r if "A" in S else 0), (S, cost, tab)
                    cnt += 1
    print("family d=%d ok" % d, round(time.time() - T0, 1))
print("instances checked:", cnt)

# degree independence of x, extreme x
t, d, r = 7, 4, 2
Ga, Gb = build(t, d, r, [0] * (t * d)), build(t, d, r, [1] * (t * d))
assert dict(Ga.degree()) == dict(Gb.degree())

# ---- 3. parameter arithmetic of the final bound, for a wide range (exact integer checks)
for d in range(4, 200, 2):
    for t in (d + 1, d + 2, 3 * d):
        N = t * d
        for p in range(1, d // 4 + 1):
            r = 2 * p
            assert r <= d // 2 <= t and N >= 2 * p + 1 and N >= r and N - (p + 1) >= p      # min-cut table conditions
            assert 2 * (N - p + 1) * (p + 1) >= N * p                                       # (N-p+1)(p+1) >= Np/2
            assert 2 * (p - 1) < r < 2 * (p + 1)
print("arithmetic ok", round(time.time() - T0, 1))

# ---- 4. adversary relation of the Hamming-weight bound (brute force, tiny N): m, m', l_{x,i}, l_{y,i}, ratio
for N in range(3, 9):
    for p in range(1, N):
        X = [frozenset(c) for c in itertools.combinations(range(N), p - 1)]
        Y = [frozenset(c) for c in itertools.combinations(range(N), p + 1)]
        R = {x: [y for y in Y if x < y] for x in X}
        Ry = {y: [x for x in X if x < y] for y in Y}
        assert all(len(R[x]) == comb(N - p + 1, 2) for x in X) and all(len(Ry[y]) == comb(p + 1, 2) for y in Y)
        for x in X:
            for y in R[x]:
                for i in y - x:                      # coordinates where x and y differ
                    lx = sum(1 for y2 in R[x] if i in y2 - x)
                    ly = sum(1 for x2 in Ry[y] if i in y - x2)
                    assert lx == N - p and ly == p
        # ab/l = (N-p+1)(p+1)/4 exactly
        assert 4 * comb(N - p + 1, 2) * comb(p + 1, 2) == (N - p + 1) * (N - p) * (p + 1) * p
print("adversary relation ok", round(time.time() - T0, 1))

# ---- 5. consistency only (not a proof): approximate degree of the symmetric problem via LP vs sqrt(N p)
try:
    import numpy as np
    from scipy.optimize import linprog
    def approx_deg(N, p):
        ks = np.arange(N + 1); xs = 2 * ks / N - 1
        for D in range(1, N + 1):
            V = np.polynomial.chebyshev.chebvander(xs, D)
            # variables: coefficients c (D+1); constraints 0<=V c<=1, V c[p-1]<=1/3, V c[p+1]>=2/3
            A = np.vstack([V, -V]); b = np.concatenate([np.ones(N + 1), np.zeros(N + 1)])
            A = np.vstack([A, V[p - 1], -V[p + 1]]); b = np.concatenate([b, [1 / 3, -2 / 3]])
            res = linprog(np.zeros(D + 1), A_ub=A, b_ub=b, bounds=[(None, None)] * (D + 1), method="highs")
            if res.status == 0: return D
        return None
    for N, p in [(50, 2), (100, 2), (200, 2), (200, 8), (400, 4), (400, 16)]:
        D = approx_deg(N, p)
        print("  N=%d p=%d approx degree %d, sqrt(Np)=%.2f" % (N, p, D, math.sqrt(N * p)))
        assert D >= 0.25 * math.sqrt(N * p)  # consistency with Omega(sqrt(Np)); small constant
except ImportError:
    print("scipy missing: LP consistency check skipped")
print("ALL OK", round(time.time() - T0, 1), "s")
