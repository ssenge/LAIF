"""Checks for README.md, Theorem 2: news that travels one road per round, and the rule of nested regions."""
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

def leaves(t): return [t] if isinstance(t, (int, np.integer)) else leaves(t[1]) + leaves(t[2])
def bends(t, a, b, E, P):  # ends of the roads, start of every parallel region
    if isinstance(t, (int, np.integer)): E[t] = (a, b); return
    if t[0] == "P": P[id(t)] = (a, t); bends(t[1], a, b, E, P); bends(t[2], a, b, E, P)
    else: v = "v%d" % len(E) + "_%d" % len(P) + "_%d" % id(t); bends(t[1], a, v, E, P); bends(t[2], v, b, E, P)
def hops(E, s):
    d, todo = {s: 0}, [s]
    for v in todo:
        for a, b in E.values():
            for x, y in ((a, b), (b, a)):
                if x == v and y not in d: d[y] = d[v] + 1; todo.append(y)
    return d
def setup(T):
    E, P = {}, {}; bends(T, "s", "t", E, P); H = {v: hops(E, v) for v in {p[0] for p in P.values()}}
    return E, {i: max(H[v][E[a][0]] for a in leaves(t)) for i, (v, t) in P.items()}, H
def act(t, y, k, A, Rs, c, Lam, g, F):
    """Region t gets y grid steps in round k. A start of a parallel region sees only the roads inside, A[t] rounds old."""
    if isinstance(t, (int, np.integer)): F[t] = g[y]; return
    if t[0] == "S": act(t[1], y, k, A, Rs, c, Lam, g, F); act(t[2], y, k, A, Rs, c, Lam, g, F); return
    seen = np.full(len(c), np.nan); i = leaves(t); seen[i] = Rs[max(k - A[id(t)], 0)][i]
    s = up(t[1], c, seen, Lam, g)[0][:y + 1] + up(t[2], c, seen, Lam, g)[0][:y + 1][::-1]; u = int(np.argmin(s)); act(t[1], u, k, A, Rs, c, Lam, g, F); act(t[2], y - u, k, A, Rs, c, Lam, g, F)
real = lambda F, c, R, Lam: c @ F + Lam * np.maximum(0, F - R).sum()
# 1. upper bound on random series-parallel networks
W, Lam, worst, better, tested = 10, 3.0, 0.0, 0, 0
for case in range(40):
    n = int(r.integers(3, 16)); cnt = 0; T = binary(sp(n, r.choice(["S", "P"]))); E, A, _ = setup(T); c = r.uniform(.5, 4, n); K = 50; Rs = np.empty((K, n)); Rs[0] = r.integers(0, W + 1, n); g = np.arange(W + 1.)
    for k in range(1, K): Rs[k] = np.where(r.random(n) < .06, r.integers(0, W + 1, n), Rs[k - 1])
    par = []; st = [T]
    while st:
        t = st.pop()
        if not isinstance(t, (int, np.integer)): st += [t[1], t[2]]; par += [t] if t[0] == "P" else []
    lim = 0.0; tot = 0.0
    for t in par:
        for J in (t[1], t[2]):
            f = [up(J, c, Rs[k], Lam, g)[0] for k in range(K)]; lim += A[id(t)] * sum(np.ptp(f[k] - f[k - 1]) for k in range(1, K))
    for k in range(K):
        F = np.zeros(n); act(T, W, k, A, Rs, c, Lam, g, F); x = real(F, c, Rs[k], Lam) - up(T, c, Rs[k], Lam, g)[0][-1]; assert x > -1e-7; tot += x
    assert tot <= lim + 1e-6, (case, tot, lim); worst = max(worst, tot / lim if lim else 0); tested += lim > 0
print("upper bound: largest total excess / bound", round(worst, 3), "on", tested, "networks with a bound above 0")
# 2. the network of nested detours: distances, excess of the rule against both bounds
def nested(d, e, b, Lam, off):  # one network; returns tree, costs, capacities, number of z
    n0 = off; main = list(range(off, off + d[-1] + 1)); z = main[-1]; off += d[-1] + 1; c = [1.0] * (d[-1] + 1); R = [float(sum(b))] * (d[-1] + 1)
    chain = lambda i: i[0] if len(i) == 1 else ("S", i[0], chain(i[1:])); T, last = z, 0
    for i, di in enumerate(d):
        if di > last: T = ("S", chain(main[len(main) - 1 - di:len(main) - 1 - last]), T); last = di
        B = list(range(off, off + di + 1)); off += di + 1; c += [1.0 + e[i] / (di + 1)] * (di + 1); R += [float(b[i])] * (di + 1); T = ("P", T, chain(B))
    return T, c, R, z
for case in range(6):
    m = int(r.integers(1, 5)); d = sorted(int(x) for x in r.choice(np.arange(0, 9), m, replace=False)); d = d if d[-1] else [2]; m = len(d); b = [int(x) for x in r.integers(1, 5, m)]; L = 4.0; e = list(r.uniform(L / 4, 3 * L / 4, m)) if case % 2 else [L / 2] * m
    T, c, R0, z = nested(d, e, b, L, 0); c, R0 = np.array(c), np.array(R0); E, A, H = setup(T); W2 = sum(b); g = np.arange(W2 + 1.); D = d[-1]
    assert sorted(H[v][E[z][0]] for v in H) == d and sorted(A.values()) == d
    N = 400; S = np.repeat(r.integers(0, 2, N + 1), D); cache, ex = {}, []
    for k in range(D, len(S)):
        q = tuple(S[k - x] for x in d) + (S[k],)
        if q not in cache:
            Rs = np.tile(R0, (D + 1, 1)); Rs[:, z] = W2 * S[k - D:k + 1]; F = np.zeros(len(c)); act(T, W2, D, A, Rs, c, L, g, F); cache[q] = real(F, c, Rs[D], L) - up(T, c, Rs[D], L, g)[0][-1]
            want = sum((e[i] if S[k] else L - e[i]) * b[i] for i in range(m) if S[k - d[i]] != S[k]); assert abs(cache[q] - want) < 1e-9, (cache[q], want)
        ex.append(cache[q])
    s = sum(x * y for x, y in zip(d, b)); per = sum(ex) / N; assert L / 8 * s < per * 1.001 and abs(per - L / 4 * s) < .15 * L / 4 * s, (per, L / 4 * s)
    # best hedge of the nodes without news, nodes with news free: linear program over the two values of the coin
    n = len(c); V = sorted({v for ab in E.values() for v in ab} - {"t"}); M = np.array([[(E[a][0] == v) * 1. - (E[a][1] == v) for a in range(n)] for v in V]); dem = np.array([W2 * (v == "s") for v in V], float); low = 0.0
    if n < 40:
        first = [[a for a in range(n) if E[a][0] == v and c[a] > 1.0][0] for v in sorted(H, key=lambda v: H[v][E[z][0]])]
        for t in range(D):
            U = [first[i] for i in range(m) if d[i] > t]; Z = np.zeros((len(V), n)); o = np.r_[c, np.full(n, L), c, np.full(n, L)] / 2; I = np.eye(n); O = np.zeros((n, n)); r1, r0 = R0.copy(), R0.copy(); r0[z] = 0
            same = np.zeros((len(U), 4 * n)); same[range(len(U)), U] = 1; same[range(len(U)), [2 * n + a for a in U]] = -1
            low += linprog(o, np.block([[I, -I, O, O], [O, O, I, -I]]), np.r_[r1, r0], np.vstack([np.c_[M, Z, Z, Z], np.c_[Z, Z, M, Z], same]), np.r_[dem, dem, np.zeros(len(U))]).fun - sum(up(T, c, x, L, g)[0][-1] for x in (r1, r0)) / 2
        assert L / 8 * s - 1e-6 <= low <= per * 1.15 and (case % 2 or abs(low - L / 4 * s) < 1e-6), (low, L / 8 * s, per)
    print(f"d {d} b {b}: mean excess per throw, rule {per:.1f}; expected {L / 4 * s:.1f}; least possible {low:.1f} (0: not computed); bound {L / 8 * s:.1f}")
# exact mean over the four pairs of coins, the tight case of part 1, and one common age against ages by level
def total(net, d, Sz, L, common=False):  # Sz: share of the capacity of z per round; returns excess and the bound of part 1
    T, c, R0, z = net; c, R0 = np.array(c), np.array(R0); E, A, H = setup(T); W2 = int(max(R0)); g = np.arange(W2 + 1.); A = {i: max(A.values()) if common else x for i, x in A.items()}
    Rs = np.tile(R0, (len(Sz), 1)); Rs[:, z] = W2 * np.array(Sz); ex = 0.0; F = np.zeros(len(c)); st, lim = [T], 0.0
    for k in range(len(Sz)): act(T, W2, k, A, Rs, c, L, g, F); ex += real(F, c, Rs[k], L) - up(T, c, Rs[k], L, g)[0][-1]
    while st:
        t = st.pop()
        if isinstance(t, (int, np.integer)): continue
        st += [t[1], t[2]]
        if t[0] == "P":
            for J in (t[1], t[2]): f = [up(J, c, x, L, g)[0] for x in Rs]; lim += A[id(t)] * sum(np.ptp(b - a) for a, b in zip(f, f[1:]))
    return ex, lim
for d, e, b in (([2, 3, 5], [1.0, 2.5, 3.0], [1, 3, 2]), ([0, 4], [3.0, 1.2], [2, 2]), ([1, 2, 3, 4], [2.0] * 4, [1, 2, 1, 3])):
    N1 = nested(d, e, b, 4.0, 0); D = d[-1]; mean = np.mean([total(N1, d, [o] * D + [n] * D, 4.0)[0] for o in (0, 1) for n in (0, 1)]); assert abs(mean - sum(x * y for x, y in zip(d, b))) < 1e-9
x, lim = total(nested([3], [3.96], [2], 4.0, 0), [3], [0] * 4 + [1] * 8, 4.0); assert .98 * lim < x <= lim + 1e-9; print("part 1, single rise: excess / bound", round(x / lim, 3))
for m in (2, 4, 6):
    d = list(range(1, m + 1)); T, c, R, z = nested(d, [4 - .01 * (i + 1) for i in range(m)], [1] * m, 4.0, 0); R = [float(m)] * len(R); dip = [1] * (m + 1) + [0] + [1] * (m + 2)
    a, b = total((T, c, R, z), d, dip, 4.0)[0], total((T, c, R, z), d, dip, 4.0, True)[0]; ga = np.mean([[total(nested(d, [2.0] * m, [1] * m, 4.0, 0), d, [o] * m + [n] * m, 4.0, x)[0] for x in (True, False)] for o in (0, 1) for n in (0, 1)], axis=0)
    assert a > .9 * m * b > 0 and ga[0] > ga[1]; print(f"{m} levels: ages by level / one common age, one-round drop {a / b:.2f}, random sequence of part 2 {ga[1] / ga[0]:.2f}")
# 3. one centre: ages from the distances and rounds without the new coin, for every place of the centre
for M_, h in ((3, 2), (4, 3), (6, 4), (9, 3)):
    T, c, R, zs, off = None, [], [], [], 0
    for j in range(M_):
        t, a, b, z = nested([h - 1], [2.0], [1], 4.0, off); T = t if T is None else ("S", T, t); c += a; R += b; zs.append(z); off += len(a)
    E, A, H = setup(T); assert set(A.values()) == {h - 1}; nodes = {v for ab in E.values() for v in ab}; f = {}
    starts = [E[2 * h * j][0] for j in range(M_)]; assert all(H[s][E[z][0]] == h - 1 for s, z in zip(starts, zs))
    for v in nodes:
        q = hops(E, v); f[v] = sum(min(M_ * h, q[E[zs[j]][0]] + q[starts[j]]) for j in range(M_)) / (M_ * (h - 1))
    assert min(f.values()) >= (M_ - 1) ** 2 / (2 * M_); print(f"M {M_} h {h}: best place of a centre loses {min(f.values()):.2f} times as much as nested regions; bound {(M_ - 1) ** 2 / (2 * M_):.2f}")
