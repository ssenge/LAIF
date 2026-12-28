"""Exact check from the definition: p-topplings, sink, threshold = degree. All connected multigraphs, <= 3 non-sink
vertices, multiplicities 0..2, up to relabelling of the non-sink vertices. Empty topplings are kept.
Usage: python3 check.py [largest number of non-sink vertices, default 2] [processes, default 1]. Needs python-flint."""
import itertools, sys, time
from collections import defaultdict
from flint import fmpq as Q, fmpq_mat
from multiprocessing import Pool
PS = [Q(1, 4), Q(1, 2), Q(3, 4), Q(1)]

def graphs(n):
    """matrix entries keyed by pairs (i<j), vertex n is the sink"""
    pairs, seen = list(itertools.combinations(range(n + 1), 2)), set()
    for mult in itertools.product(range(3), repeat=len(pairs)):
        m = dict(zip(pairs, mult))
        comp, grew = {n}, True
        while grew:
            new = {x for e in pairs if m[e] and (e[0] in comp) != (e[1] in comp) for x in e} - comp
            comp |= new; grew = bool(new)
        if len(comp) <= n: continue
        key = min(tuple(m[tuple(sorted((q[a], q[b])))] for a, b in pairs)
                  for s in itertools.permutations(range(n)) for q in [s + (n,)])
        if key not in seen:
            seen.add(key); yield [e for e in pairs for _ in range(m[e])]

def solve(n, edges, p, last):
    """stationary law, checks A_x mu = mu, returns (mean deficits, E vector); last: topple the last unstable vertex"""
    at = [[(b if a == v else a) for a, b in edges if v in (a, b)] for v in range(n)]
    d = [len(x) for x in at]
    law = []                                   # toppling law: change vector -> probability, by enumerating all subsets
    for v in range(n):
        D = defaultdict(lambda: Q(0))
        for bits in itertools.product((0, 1), repeat=d[v]):
            c, w = [0] * n, Q(1)
            for b, u in zip(bits, at[v]):
                w *= p if b else 1 - p
                if b:
                    c[v] -= 1
                    if u < n: c[u] += 1
            if w != 0: D[tuple(c)] += w
        law.append(D)
    stable = list(itertools.product(*[range(k) for k in d])); ix = {h: i for i, h in enumerate(stable)}
    S = len(stable)
    add = lambda h, c: tuple(a + b for a, b in zip(h, c))
    unit = lambda x: tuple(int(i == x) for i in range(n))
    move, todo = {}, [add(h, unit(x)) for h in stable for x in range(n)]
    while todo:                                # all unstable configurations that can occur
        h = todo.pop()
        if h in ix or h in move: continue
        bad = [v for v in range(n) if h[v] >= d[v]]; v = bad[-1 if last else 0]
        move[h] = (v, [(add(h, c), w) for c, w in law[v].items()]); todo += [k for k, _ in move[h][1]]
    row = {h: {i: Q(1)} for h, i in ix.items()}  # law of the final stable state; column S = expected sum of p (h_v - d_v)
    for M in sorted({sum(h) for h in move}):
        L = [h for h in move if sum(h) == M]; pos = {h: i for i, h in enumerate(L)}
        A = [[Q(int(i == j)) for j in range(len(L))] for i in range(len(L))]
        B = [[Q(0)] * (S + 1) for _ in L]
        for i, h in enumerate(L):
            v, out = move[h]; B[i][S] += p * (h[v] - d[v])
            for k, w in out:
                if k in pos: A[i][pos[k]] -= w
                else:
                    for c, y in row[k].items(): B[i][c] += w * y
        X = fmpq_mat(A).solve(fmpq_mat(B)).tolist()
        for i, h in enumerate(L): row[h] = {c: y for c, y in enumerate(X[i]) if y != 0}
    K = [[Q(0)] * S for _ in range(S)]         # transposed (averaged operator - 1), last equation = total mass 1
    for h, j in ix.items():
        K[j][j] -= 1
        for x in range(n):
            for c, y in row[add(h, unit(x))].items():
                if c < S: K[c][j] += y / n
    K[S - 1] = [Q(1)] * S
    mu = [r[0] for r in fmpq_mat(K).solve(fmpq_mat([[Q(int(i == S - 1))] for i in range(S)])).tolist()]
    assert sum(mu) == 1 and all(m >= 0 for m in mu)
    E = []
    for x in range(n):
        T = [Q(0)] * (S + 1)
        for h, i in ix.items():
            if mu[i] != 0:
                for c, y in row[add(h, unit(x))].items(): T[c] += mu[i] * y
        assert T[:S] == mu, "A_x mu = mu"
        E.append(T[S])
    return [sum(m * (d[v] - 1 - h[v]) for h, m in zip(stable, mu)) for v in range(n)], E

def job(a):
    n, edges = a; t = time.time()
    Lap = [[Q(0)] * n for _ in range(n)]
    for a_, b in edges:
        for v in (a_, b):
            if v < n: Lap[v][v] += 1
        if b < n: Lap[a_][b] -= 1; Lap[b][a_] -= 1
    g = fmpq_mat(Lap).inv().tolist(); G = lambda u, v: g[u][v] if u < n and v < n else Q(0)
    R = [G(a_, a_) + G(b, b) - 2 * G(a_, b) for a_, b in edges]
    tree = len(edges) == n
    inner = [e for e in edges if e[1] < n]; root = list(range(n)); forest = True
    for u, v in inner:
        while root[u] != u: u = root[u]
        while root[v] != v: v = root[v]
        forest &= u != v; root[u] = v
    res = {}
    for p in PS:
        D, E = solve(n, edges, p, False)
        assert (D, E) == solve(n, edges, p, True), "order independence"
        for v in range(n):                     # Theorem 3
            C = sum((1 - r for r, e in zip(R, edges) if v in e), Q(0))
            assert D[v] == p * C / 2 - sum(Lap[v][x] * E[x] for x in range(n)), ("Theorem 3", edges, p, v)
        assert forest == all(e == 0 for e in E) and all(e >= 0 for e in E), ("Theorem 4", edges, p)
        res[str(p)] = (sum(D), E)
    d1, E1 = res["1"]; prev = Q(0)
    for p in PS:
        dp, Ep = res[str(p)]
        assert dp <= p * d1, ("Theorem 1", edges, p)
        assert all(a_ >= p * b for a_, b in zip(Ep, E1)), ("claim of Section 6 of PROOF.md", edges, p)
        assert (dp == 0) if tree else (0 < dp and (p == 1 or dp < d1)), ("Corollary 2", edges, p)
        assert dp / p >= prev, ("def/p monotone (not claimed as proved)", edges, p); prev = dp / p
        if edges == [(0, 1), (0, 1), (0, 2)] or edges == [(0, 1), (0, 1), (1, 2)]:   # closed formula computed by hand
            assert dp == p * (2 - p) / (2 * (6 - 9 * p + 4 * p * p)), "hand example"
    return edges, tree, forest, {k: str(v[0]) for k, v in res.items()}, round(time.time() - t, 1)

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 2; L = sorted(((n, e) for n in range(1, N + 1) for e in graphs(n)), key=lambda a: len(a[1]))
    print("graphs", len(L), flush=True); k = t = 0
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 1) as P:
        for r in P.imap_unordered(job, L): k += 1; t += r[1]; print(*r, flush=True)
    print("ALL PASSED: graphs", k, "trees", t, "values of p", len(PS))
