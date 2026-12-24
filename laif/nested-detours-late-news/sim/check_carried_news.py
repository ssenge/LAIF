"""Checks for README.md, Theorem 14: the rule of carried news, simulated with linear programs, on the network of part 1, on random networks for part 2, and on two networks that show why its conditions are needed."""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse.csgraph import shortest_path
LAM = 100.0
class Net:
    def __init__(s, n, roads, dem):  # roads: (from, to, capacity, cost); dem: destination x node
        s.n, s.m = n, len(roads); s.t, s.h, s.cap, s.c = (np.array(x) for x in zip(*roads)); s.cap, s.c, s.b = s.cap.astype(float), s.c.astype(float), np.array(dem, float); s.dest = s.b.argmin(1)
        A = np.zeros((n, n)); A[s.t, s.h] = 1; s.hop = shortest_path(A, directed=False, unweighted=True)[:, s.t]; s.B = np.zeros((n, s.m)); s.B[s.t, range(s.m)] += 1; s.B[s.h, range(s.m)] -= 1; s.memo = {}
    def best(s, b, R):
        key = b.round(9).tobytes() + R.tobytes(); C = len(b)
        if key not in s.memo:
            r = linprog(np.r_[np.tile(s.c, C), np.full(s.m, LAM)], np.hstack([np.eye(s.m)] * C + [-np.eye(s.m)]), R, np.hstack([np.kron(np.eye(C), s.B), np.zeros((C * s.n, s.m))]), b.ravel()); assert r.status == 0; s.memo[key] = r.x[:C * s.m].reshape(C, s.m).clip(0)
        return s.memo[key]
    def cost(s, X, R): y = X.sum(0); return s.c @ y + LAM * np.maximum(y - R, 0).sum()
    def ride(s, start, F, stop):
        """Vehicles follow the shares of F from start to the first node in stop: flow, and how many stop where."""
        U, arr = np.zeros((len(F), s.m)), np.zeros((len(F), s.n))
        for c, d in enumerate(s.dest):
            out = np.bincount(s.t, F[c], s.n)[s.t]; w = np.where(out > 1e-9, F[c] / np.maximum(out, 1e-12), 0); w[stop[s.t] | (s.t == d)] = 0; P = np.zeros((s.n, s.n)); np.add.at(P, (s.h, s.t), w)
            y = np.linalg.solve(np.eye(s.n) - P, start[c]); U[c] = y[s.t] * w; arr[c] = np.where(stop, y, 0); arr[c, d] = 0
        return U, arr
    def carried(s, F, K, know, cap, plan):
        """Flow if the changes in K (bits) are all changes; know[v]: bits that node v knows; plan[K] keeps the flow of those that know all of K."""
        see, start, X, full = know & K, {0: s.b.clip(0)}, np.zeros_like(F), np.zeros_like(s.b)
        while start:
            T = min(start, key=lambda T: (bin(T).count("1"), T)); at = start.pop(T)
            if T == K: full = at; continue
            if T and T not in plan: s.carried(F, T, know, cap, plan)
            new = (see & ~T) != 0; u, a = s.ride(np.where(new, 0, at), plan[T] if T else F, new); X += u; a += np.where(new, at, 0)
            for v in np.unique(see[new]): start[T | v] = start.get(T | v, 0) + np.where(new & (see == v), a, 0)
        b = full.copy(); b[np.arange(len(b)), s.dest] = -full.sum(1); plan[K] = s.best(b, cap(K) - X.sum(0)); return X + plan[K]
def run(W, F, road, new, know):
    def cap(K): R = W.cap.copy(); [R.__setitem__(z, x) for i, (z, x) in enumerate(zip(road, new)) if K >> i & 1]; return R
    return lambda K: W.carried(F, K, know, cap, {}), cap
def two(W, F, road, new, know):
    f, cap = run(W, F, road, new, know); G1, G2, X = f(1), f(2), f(3); o = lambda Y, R: np.maximum(Y.sum(0) - R, 0); V0 = W.cost(F, W.cap); H = G1 + G2 - F
    I = (o(H, cap(3)) - o(G1, cap(1)) - o(G2, cap(2)) + o(F, W.cap)).sum(); g1, g2 = (G1 - F).sum(0), (G2 - F).sum(0); apart = not ((np.abs(G1 - F).max(1) > 1e-6) & (np.abs(G2 - F).max(1) > 1e-6)).any()
    calm = (F.sum(0) <= W.cap + 1e-9).all() and all(new[i] >= W.cap[road[i]] or g[road[i]] < 1e-7 for i, g in ((0, g2), (1, g1))) and (o(H, W.cap)[(g1 > 1e-7) & (g2 > 1e-7)] < 1e-7).all()
    return W.cost(X, cap(3)) - V0, W.cost(G1, cap(1)) - V0, W.cost(G2, cap(2)) - V0, I, apart, calm
def part1():
    for m, L, N in ((2, 2, 1), (2, 4, 3), (3, 3, 2), (4, 2, 3)):
        ro, nx, a, b = [], m + 2, m, m + 1
        def way(u, v, k, cap):
            nonlocal nx
            for i in range(k):
                w = v if i == k - 1 else nx; nx += w == nx; ro.append((u, w, cap, 1)); u = w
        zs = []
        for i in range(m): x = nx; nx += 1; zs.append(len(ro)); ro.append((i, x, 1, N + L)); way(x, b, N, m); way(i, a, N, m)
        e = nx; nx += 1; way(a, e, L, 1); way(e, b, N, m); d = np.zeros((1, nx)); d[0, :m] = 1; d[0, b] = -m; W = Net(nx, ro, d); F = np.zeros((1, W.m))
        for z in zs: F[0, z:z + N + 1] = 1
        assert abs(W.cost(F, W.cap) - W.cost(W.best(W.b, W.cap), W.cap)) < 1e-6
        for t in range(N):
            f, cap = run(W, F, zs, [0] * m, sum((W.hop[:, z] <= t).astype(int) << i for i, z in enumerate(zs))); R = cap(2 ** m - 1); o = W.cost(W.best(W.b, R), R); assert abs(W.cost(f(2 ** m - 1), R) - o - (m - 1) * (L - 1) * LAM) < 1e-5 and abs(W.cost(F, R) - o - LAM) < 1e-5
    print("part 1: excess (m - 1)(L - 1) times that of waiting on 4 networks")
def part2():
    g = np.random.default_rng(1); used = pos = calm = n = 0
    for _ in range(260):
        k = int(g.integers(5, 9)); e = {(i, (i + 1) % k) for i in range(k)} | {((i + 1) % k, i) for i in range(k)} | {(int(u), int(v)) for u, v in g.integers(0, k, (k, 2)) if u != v}; C = 3; d = np.zeros((C, k))
        for c in range(C): u, v = g.choice(k, 2, replace=False); d[c, u], d[c, v] = 1, -1
        W = Net(k, [(u, v, float(g.integers(1, 4)), 1 + g.random()) for u, v in sorted(e)], d); F = W.best(W.b, W.cap); on = np.flatnonzero(F.sum(0) > 1e-6)
        if len(on) < 2: continue
        z = g.choice(on, 2, replace=False); new = [0.0 if g.random() < .7 else W.cap[x] + 1 for x in z]; s = int(g.integers(0, 2))
        for t in range(s, s + 3):
            x, a, b, I, apart, quiet = two(W, F, z, new, (W.hop[:, z[0]] <= t).astype(int) + 2 * (W.hop[:, z[1]] <= t - s)); n += 1; assert not quiet or I < 1e-6
            if apart: used += 1; pos += I > 1e-6; calm += quiet; assert x <= a + b + LAM * I + 1e-5, (x, a, b, I)
    print(f"part 2: holds in all {used} of {n} rounds within its condition, {pos} of them with I > 0; the simple condition holds in {calm}")
def limits():
    d = np.zeros((1, 6)); d[0, :2] = 1; d[0, 5] = -2; know = lambda W, z: (W.hop[:, z[0]] <= 0).astype(int) + 2 * (W.hop[:, z[1]] <= 0)
    W = Net(6, [(0, 2, 1, 1), (1, 3, 1, 1), (2, 4, 9, 1), (3, 4, 9, 1), (4, 5, 1, 1), (0, 5, 9, 4 + 1.5 * LAM), (1, 5, 9, 4 + 1.5 * LAM)], d); x, a, b, I, *_ = two(W, np.array([[1., 1, 1, 1, 2, 0, 0]]), [0, 1], [0, 0], know(W, [0, 1])); assert I > .99 and x > a + b + .9 * LAM
    W = Net(6, [(2, 4, 0, 1), (1, 3, 1, 1), (3, 2, 9, 1), (0, 2, 9, 1), (2, 5, 9, 10), (4, 5, 9, 1), (1, 5, 9, 13)], d); x, a, b, I, apart, _ = two(W, np.array([[0., 1, 1, 1, 2, 0, 0]]), [0, 1], [1, 0], know(W, [0, 1])); assert not apart and x > a + b + LAM * max(I, 0) + 1
    print("both conditions are needed: one network where two plans count the same relief, one where both move the same destination")
if __name__ == "__main__": part1(); part2(); limits()
