"""Checks for the page. Costs are matrices; ties are always resolved against the planner."""
import itertools, numpy as np
INF = 10**6
g_ = np.random.default_rng(0)

def dist(A):
    n = len(A); D = np.where(A, 1, INF); np.fill_diagonal(D, 0)
    for k in range(n): D = np.minimum(D, D[:, [k]] + D[[k]])
    return np.where(D >= INF, INF, D)

def served(D, c, H, moves=False):
    """Matrix of served pairs: every choice among minimizers must lead to g. Optionally the largest number of steps."""
    n = len(D); ok = np.ones((n, n), bool); worst = 0
    for g in range(n):
        good = {g: 0}
        nxt = {}
        for s in range(n):
            w = [x for x in range(n) if D[s, x] <= H]; m = min(c[x, g] for x in w)
            nxt[s] = [x for x in w if c[x, g] == m]
        change = True
        while change:
            change = False
            for s in range(n):
                if s not in good and s not in nxt[s] and all(x in good for x in nxt[s]):
                    good[s] = max(good[x] + D[s, x] for x in nxt[s]); change = True
        for s in range(n):
            if s not in good: ok[s, g] = False
            else: worst = max(worst, good[s])
    return (ok, worst) if moves else ok

def works(D, c, H): return bool((served(D, c, H) | (D >= INF)).all())

def comps(D): 
    R = (D < INF) & (D.T < INF); return [np.flatnonzero(r) for r in np.unique(R, axis=0)]

def acyclic(D):
    n = len(D); P = {p: i for i, p in enumerate(itertools.combinations(range(n), 2))}; m = len(P)
    if m == 0: return True
    M = np.zeros((m, m), bool); k = lambda a, b: P[min(a, b), max(a, b)]
    for g in range(n):
        for a in range(n):
            for b in range(n):
                if len({a, b, g}) == 3 and D[a, g] < D[b, g]: M[k(a, g), k(b, g)] = True
    for i in range(m): M |= M[:, [i]] & M[[i]]
    return not M.diagonal().any()

def thm3(D):
    """The cost of Theorem 3 and its H."""
    n = len(D); C = comps(D); d = max(D[np.ix_(c, c)].max() for c in C); H = d // 2 + 1
    where = {x: i for i, c in enumerate(C) for x in c}
    depth = {i: sum(D[C[j][0], C[i][0]] < INF for j in range(len(C))) for i in range(len(C))}   # number of ancestors
    rank = {i: r for r, i in enumerate(sorted(range(len(C)), key=lambda i: depth[i]))}
    big = 10 * n; c = np.zeros((n, n))
    for a, b in itertools.combinations(range(n), 2):
        i, j = where[a], where[b]; lo, hi = sorted((D[a, b], D[b, a]))
        if i == j:
            v = min([0] if hi <= H else [2 * k for k in range(1, H) if hi <= H + k] + [2 * k - 1 for k in range(1, H) if lo <= k])
            c[a, b] = 1 + v + big * rank[i]
        elif lo < INF: c[a, b] = 5 * n + lo + big * rank[j if D[a, b] < INF else i]
        else: c[a, b] = big * (n + 1)
        c[b, a] = c[a, b]
    c[np.diag_indices(n)] = -1
    return c, H

def girth(D, c): return min([D[a, b] + D[b, a] for a in c for b in c if a != b], default=None)

def cycle(N): A = np.zeros((N, N), bool); A[np.arange(N), (np.arange(N) + 1) % N] = True; return A

def worlds():
    for n in (2, 3, 4):
        off = [(i, j) for i in range(n) for j in range(n) if i != j]
        for bits in itertools.product((0, 1), repeat=len(off)):
            A = np.zeros((n, n), bool)
            for (i, j), b in zip(off, bits): A[i, j] = b
            yield A
    for _ in range(3000):
        n = int(g_.integers(5, 9)); A = g_.random((n, n)) < g_.uniform(.1, .5); np.fill_diagonal(A, False); yield A

cnt = 0
for A in worlds():
    D = dist(A); n = len(D); cnt += 1
    if n <= 6: assert acyclic(D) == all(acyclic(D[np.ix_(c, c)]) for c in comps(D))                 # Prop 1
    c, H = thm3(D); ok, steps = served(D, c, H, True); assert (ok | (D >= INF)).all()              # Thm 3
    if len(comps(D)) == 1: assert steps <= H * (2 * H - 1)
    for K in comps(D):                                                                              # Prop 2 on random costs
        ga = girth(D, K)
        if ga and ga > 2:
            r = g_.random((n, n)); r = r + r.T; np.fill_diagonal(r, -1); assert not works(D, r, (ga + 1) // 2 - 1)
print("Propositions 1, 2 and Theorem 3:", cnt, "worlds")

for N in range(3, 16):
    D = dist(cycle(N)); c, H = thm3(D); assert H == (N + 1) // 2 and works(D, c, H)                 # Cor 4
    k = np.arange(N); circ = np.minimum((k[:, None] - k) % N, (k - k[:, None]) % N)
    assert works(D, circ, N - 1) and not works(D, circ, N - 2)
    q = (N + 1) // 2; c = np.abs(k[:, None] - k); i, j = np.meshgrid(k[:q], k[q:], indexing="ij")    # Thm 5
    c[:q, q:] = 2 * N - i - (j - q); c[q:, :q] = c[:q, q:].T; np.fill_diagonal(c, -1)
    assert (~served(D, c, 1)).sum() == (N - 1)**2 // 4
for N in (3, 4):                                                                                    # optimum over all rankings
    D = dist(cycle(N)); P = list(itertools.combinations(range(N), 2)); best = 99
    for r in itertools.permutations(range(len(P))):
        c = -np.ones((N, N))
        for (a, b), v in zip(P, r): c[a, b] = c[b, a] = v
        best = min(best, (~served(D, c, 1)).sum())
    assert best == (N - 1)**2 // 4
print("Corollary 4 and Theorem 5: N = 3 to 15")

for _ in range(200):                                                                                # Prop 6 (b)
    n = int(g_.integers(3, 8)); A = g_.random((n, n)) < .35; np.fill_diagonal(A, False); D = dist(A)
    Dp = np.where(D >= INF, D[D < INF].max() + 1, D).astype(float)
    h = -1e-4 * Dp + 1e-7 * np.eye(n); W = np.linalg.solve(h, np.eye(n)).T                           # W h(g) = e_g
    assert np.abs(h @ W.T - np.eye(n)).max() < 1e-6
    c = ((h[:, None] - np.eye(n)[None])**2).sum(-1)
    for g in range(n):
        for s in range(n):
            assert all(c[s, g] < c[t, g] for t in range(n) if D[s, g] < D[t, g])
for k in (6, 12):                                                                                   # star with a potential
    X = np.r_[[[0, 0]], np.c_[np.cos(2 * np.pi * np.arange(k) / k), np.sin(2 * np.pi * np.arange(k) / k)]]
    u = np.r_[-.5, np.full(k, .5 - 1e-3)]; c = ((X[:, None] - X)**2).sum(-1) + u[:, None]
    A = np.zeros((k + 1, k + 1), bool); A[0, 1:] = A[1:, 0] = True; D = dist(A)
    assert all(c[s, g] < c[t, g] for g in range(k + 1) for s in range(k + 1) for t in range(k + 1) if D[s, g] < D[t, g])
print("Proposition 6 and the star")

A = np.zeros((6, 6), bool); A[:5, :5] = cycle(5); A[0, 5] = A[2, 5] = True; D = dist(A)              # replanning, with exits
c = -np.ones((6, 6))
for v, p in enumerate("25 24 14 45 23 13 12 04 35 03 05 02 01 15 34".split()): a, b = map(int, p); c[a, b] = c[b, a] = v
for g in range(6):
    for s in range(6):
        if D[s, g] >= INF: continue
        front = {s}
        for _ in range(60):                          # all states the replanning planner can be in
            new = set()
            for x in front - {g}:
                w = [y for y in range(6) if D[x, y] <= 2]; m = min(c[y, g] for y in w)
                for y in w:
                    if c[y, g] == m: assert y != x; new |= {z for z in range(6) if A[x, z] and D[z, y] == D[x, y] - 1}
            front = new
        assert not front
print("Example with exits")

def least(D):                                        # least H in a strongly connected world: rank pairs greedily
    n = len(D)
    for H in range(1, n):
        L = set(); grow = True
        while grow:
            grow = False
            for a, b in itertools.combinations(range(n), 2):
                if (a, b) in L: continue
                if all(D[s, g] <= H or any(D[s, x] <= H and x != g and (min(x, g), max(x, g)) in L for x in range(n)) for s, g in ((a, b), (b, a))):
                    L.add((a, b)); grow = True
        if len(L) == n * (n - 1) // 2: return H
for N in range(5, 16):
    A = cycle(N); assert least(dist(A)) == (N + 1) // 2
    A[1, 0] = True; assert least(dist(A)) == N // 2
print("Loop with a reversed edge: N = 5 to 15")
