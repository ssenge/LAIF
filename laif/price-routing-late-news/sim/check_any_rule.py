"""Checks for README.md, Theorem 8: curves passed up and down a tree of regions on random series-parallel networks, their loss, and the lower bound for hop-by-hop news."""
import numpy as np
from math import ceil, log2
from scipy.optimize import linprog
r = np.random.default_rng(8)
def sp(n, kind):  # random series-parallel network with n roads: road number, or (kind, parts)
    global cnt
    if n == 1: cnt += 1; return cnt - 1
    k = int(r.integers(2, min(n, 4) + 1)); cut = np.sort(r.choice(np.arange(1, n), k - 1, replace=False)); return (kind, [sp(int(x), "SP"[kind == "S"]) for x in np.diff(np.r_[0, cut, n])])
size = lambda t: 1 if isinstance(t, (int, np.integer)) else sum(map(size, t[1]))
nest = lambda t: 0 if isinstance(t, (int, np.integer)) else 1 + max(map(nest, t[1]))
def binary(t):
    """Pairs; each part of a composition at depth <= log2(w'/w) + 2 (Gilbert-Moore code, in the given order)."""
    if isinstance(t, (int, np.integer)): return t
    w = np.array([size(x) for x in t[1]], float); mid = (np.cumsum(w) - w / 2) / w.sum()
    def build(i, lo, hi):
        if len(i) == 1: return binary(t[1][i[0]])
        m = (lo + hi) / 2; a, b = [j for j in i if mid[j] < m], [j for j in i if mid[j] >= m]
        return build(b, m, hi) if not a else build(a, lo, m) if not b else (t[0], build(a, lo, m), build(b, m, hi))
    return build(list(range(len(w))), 0.0, 1.0)
height = lambda t: 0 if isinstance(t, (int, np.integer)) else 1 + max(height(t[1]), height(t[2]))
def roads(t, a, b, E):  # end nodes of the roads
    if isinstance(t, (int, np.integer)): E[t] = (a, b); return
    if t[0] == "P": [roads(x, a, b, E) for x in t[1]]; return
    p = [a] + [object() for _ in t[1][1:]] + [b]; [roads(x, p[i], p[i + 1], E) for i, x in enumerate(t[1])]
def up(t, c, R, Lam, g):
    """Curve at the grid points g; in parallel convex curves merge by sorted slopes."""
    if isinstance(t, (int, np.integer)): return c[t] * g + Lam * np.maximum(0, g - R[t]), None, None
    A, B = up(t[1], c, R, Lam, g), up(t[2], c, R, Lam, g)
    if t[0] == "S": return A[0] + B[0], A, B
    return np.r_[0, np.cumsum(np.sort(np.r_[np.diff(A[0]), np.diff(B[0])])[:len(g) - 1])], A, B
def down(t, U, i, F, g):  # region t gets i grid steps of flow
    if isinstance(t, (int, np.integer)): F[t] = g[i]; return
    if t[0] == "S": down(t[1], U[1], i, F, g); down(t[2], U[2], i, F, g); return
    s = U[1][0][:i + 1] + U[2][0][:i + 1][::-1]; j = int(np.argmin(s)); down(t[1], U[1], j, F, g); down(t[2], U[2], i - j, F, g)
W, Lam, worst, ages = 12, 3.0, 0.0, 0.0
for case in range(40):
    n = int(r.integers(2, 25)); cnt = 0; T = sp(n, r.choice(["S", "P"])); B = binary(T); H, d = height(B), nest(T); assert cnt == n and H <= log2(n) + 2 * d + 1e-9, (H, n, d); ages = max(ages, H / (log2(n) + 2 * d))
    c = r.uniform(1, 5, n); K, A = 60, 2 * H; Rs = np.empty((K, n)); Rs[0] = r.integers(0, W + 1, n)
    for k in range(1, K): Rs[k] = np.where(r.random(n) < .1, r.integers(0, W + 1, n), Rs[k - 1])
    E = {}; roads(T, "s", "t", E); V = list({id(x) if not isinstance(x, str) else x for e in E.values() for x in e} - {"t"}); key = lambda x: x if isinstance(x, str) else id(x)
    M = np.array([[(key(E[a][0]) == v) * 1. - (key(E[a][1]) == v) for a in range(n)] for v in V]); dem = np.array([W * (v == "s") for v in V], float); tot = 0.0
    S = int(r.choice([W, 3])); g = np.arange(S + 1) * W / S  # S = W: kinks lie on the grid, exact curves; S = 3: short messages
    for k in range(K):
        F = np.zeros(n); q = Rs[max(k - A, 0)]; down(B, up(B, c, q, Lam, g), S, F, g); assert np.allclose(M @ F, dem)
        lp = lambda R: linprog(np.r_[c, np.full(n, Lam)], np.c_[np.eye(n), -np.eye(n)], R, np.c_[M, 0 * M], dem).fun
        val = lambda R: c @ F + Lam * np.maximum(0, F - R).sum()
        if k % 10 == 0: assert val(q) <= lp(q) + (S < W) * n * Lam * W / (4 * S) + 1e-7
        x = val(Rs[k]) - lp(Rs[k]); assert x > -1e-7; tot += x
    Var = Lam * np.abs(np.diff(Rs, axis=0)).sum(); lim = A * Var + (S < W) * K * n * Lam * W / (4 * S); assert tot <= lim + 1e-6
    worst = max(worst, tot / lim if lim else 0)
print("regions: optimal for the old capacities; height / (log2 n + 2d) at most", round(ages, 2), "; total excess / bound at most", round(worst, 3))
# part 1: the network itself. Rules see R of each road only up to round k - (hops, both ways); regions run up and down.
age0 = lambda h: 2 * ceil(log2(h)) + 2
def balanced(i, k): return i[0] if len(i) == 1 else (k, balanced(i[:(len(i) + 1) // 2], k), balanced(i[(len(i) + 1) // 2:], k))
for h in (4, 16, 64):
    n, W1, L1, N = 2 * h, 2.0, 3.0, 3000; tail = [("s" if a % h == 0 else (a // h, a % h)) for a in range(n)]; head = [("t" if a % h == h - 1 else (a // h, a % h + 1)) for a in range(n)]
    dist, todo = {"s": 0}, ["s"]
    for v in todo:
        for x, y in list(zip(tail, head)) + list(zip(head, tail)):
            if x == v and y not in dist: dist[y] = dist[v] + 1; todo.append(y)
    z = h - 1; hops = dist[tail[z]]; assert hops == h - 1 and max(dist[v] for v in tail) == h - 1
    c1 = np.r_[np.ones(h), np.ones(h) + L1 / 2 / h]; coin = np.r_[1, r.integers(0, 2, N)]; S1 = np.repeat(coin, h - 1).astype(float); K = len(S1); Var = L1 * W1 * np.abs(np.diff(S1)).sum()
    M1 = np.array([[(tail[a] == v) * 1. - (head[a] == v) for a in range(n)] for v in dist if v != "t"]); dem = np.array([W1 * (v == "s") for v in dist if v != "t"]); opt = {}
    for u in (0.0, 1.0): cap = np.full(n, W1); cap[z] = W1 * u; opt[u] = linprog(np.r_[c1, np.full(n, L1)], np.c_[np.eye(n), -np.eye(n)], cap, np.c_[M1, 0 * M1], dem).fun
    o = np.where(S1 == 1, opt[1.0], opt[0.0]); exc = lambda x: c1[:h].sum() * x + c1[h:].sum() * (W1 - x) + L1 * np.maximum(0, x - W1 * S1) - o  # x: flow into A per round
    seen = lambda k: S1[:max(k - hops, 0) + 1]  # what the origin knows of z
    last = np.array([seen(k)[-1] for k in range(K)]); mean = np.cumsum(S1)[np.maximum(np.arange(K) - hops, 0)] / (np.maximum(np.arange(K) - hops, 0) + 1)
    first = np.arange(K) >= h - 1; rules = {"newest": W1 * last, "opposite": W1 * (1 - last), "mean": W1 * mean, "half": np.full(K, W1 / 2), "random": W1 * r.random(K), "majority": W1 * (mean > .5)}
    low = min(exc(x)[first].mean() for x in rules.values()) / W1 / L1; assert all(abs(exc(x)[first].mean() / W1 / L1 - .25) < .02 for x in rules.values()), low
    assert exc(rules["newest"]).sum() <= (h - 1) * Var + 1e-6
    t = ("P", balanced(list(range(h)), "S"), balanced(list(range(h, n)), "S")); A = 2 * height(t); assert A == age0(h); split = {}
    for u in (0.0, 1.0):
        for S in (1, 4): cap = np.full(n, W1); cap[z] = W1 * u; F = np.zeros(n); g = np.arange(S + 1) * W1 / S; down(t, up(t, c1, cap, L1, g), S, F, g); assert split.setdefault(u, F[0]) == F[0]  # S = 1 is exact here
    x = np.array([split[S1[max(k - A, 0)]] for k in range(K)]); reg = exc(x); assert reg.min() > -1e-6 and reg.sum() <= A * Var + 1e-6
    print(f"h {h:3d}: mean excess per round / (W Lam): best of {len(rules)} rules with hop-by-hop news {low:.3f}, regions {reg[first].mean() / W1 / L1:.3f} (age {A})")
age = lambda h: 2 * ceil(log2(h)) + 2
assert all(4 * age(h) < h - 1 for h in range(66, 5000)) and not 4 * age(65) < 64 and all(age(h) < h - 1 for h in range(12, 5000)) and not age(11) < 10
# one road each, one change: the factor 1 in A Var is reached, and short messages can lose more than exact ones
two = lambda x, R, c, L=1.0: c[0] * x + c[1] * (1 - x) + L * max(0, x - R[0]) + L * max(0, 1 - x - R[1])
best = lambda R, c: min(two(x, R, c) for x in (0, 1, min(1, R[0]), max(0, 1 - R[1])))
assert abs(two(1, (0, 1), (1, 1 + 1e-9)) - best((0, 1), (1, 1 + 1e-9)) - 1) < 1e-6  # all on road 1 by the old R = (1, 1); change of size 1
for h in range(2, 65):
    t = ("P", [("S", list(range(h))), ("S", list(range(h, 2 * h)))]); bal = lambda i: i[0] if len(i) == 1 else ("S", bal(i[:(len(i) + 1) // 2]), bal(i[(len(i) + 1) // 2:]))
    assert 2 * height(("P", bal(list(range(h))), bal(list(range(h, 2 * h))))) == age(h) and size(t) == 2 * h
