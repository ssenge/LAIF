"""Checks for README.md, Theorem 8: the first informed node against circles, trees and random rules with routes; best routes in advance; signposts and two changes."""
import numpy as np
from scipy.optimize import linprog
from check_circles import Net, random_tree, rule
def paths(N, a, b, seen=()):
    if a == b: yield (); return
    for i, (u, v) in enumerate(N.ro):
        if u == a and v not in seen and v != a: yield from ((i,) + p for p in paths(N, v, b, seen + (a,)))
def split(N, F):
    """Routes of a flow: list of (destination row, route, amount)."""
    out = []
    for k, f in enumerate(F.copy()):
        o, d = int(np.argmax(N.b[k])), int(np.argmin(N.b[k])); left = N.b[k, o]
        while left > 1e-7:
            p = next(p for p in paths(N, o, d) if min(f[list(p)]) > 1e-9); y = min(left, min(f[list(p)])); f[list(p)] -= y; left -= y; out.append((k, p, y))
    return out
def cut(N, p, know):
    """Roads before the first informed node, and this node."""
    for j, i in enumerate(p):
        if N.ro[i][0] in know: return p[:j], N.ro[i][0]
    return p, None
def first(N, x, know, R):
    """Least cost over the flows in which vehicles follow x up to the first informed node; node form."""
    K = len(N.b); u = np.zeros(N.m); b = np.zeros((K, N.n))
    for k, p, y in x:
        pre, v = cut(N, p, know); u[list(pre)] += y
        if v is not None: b[k, v] += y; b[k, int(np.argmin(N.b[k]))] -= y
    A = np.hstack([np.tile(np.eye(N.m), K), -np.eye(N.m)]); E = np.hstack([np.kron(np.eye(K), N.B), np.zeros((K * N.n, N.m))])
    s = linprog(np.r_[np.tile(N.c, K), np.full(N.m, N.Lam)], A, R - u, E, b.ravel()); assert s.status == 0; return s.fun + N.c @ u
def advance(N, P, states):
    """Part 2 as one linear program over all routes; states = (weight, informed nodes, capacities). Returns value and routes."""
    cols = len(P); c = np.zeros(cols); Aub, bub, Aeq, beq, blocks = [], [], [], [], []
    for w, know, R in states:
        tails = sorted({(k, v) for k, p in P for v in [cut(N, p, know)[1]] if v is not None}); Q = [(j, q) for j, (k, v) in enumerate(tails) for q in paths(N, v, int(np.argmin(N.b[k])))]
        pre = np.zeros((N.m, len(P))); arr = np.zeros((len(tails), len(P)))
        for h, (k, p) in enumerate(P):
            a, v = cut(N, p, know); pre[list(a), h] = 1
            if v is not None: arr[tails.index((k, v)), h] = 1
        new = np.zeros((N.m, len(Q))); use = np.zeros((len(tails), len(Q)))
        for h, (j, q) in enumerate(Q): new[list(q), h] = 1; use[j, h] = 1
        blocks.append((w, pre, new, arr, use, R))
    tot = len(P) + sum(b[2].shape[1] + N.m for b in blocks); c = np.zeros(tot); at = len(P)
    for w, pre, new, arr, use, R in blocks:
        q = new.shape[1]; c[:len(P)] += w * N.c @ pre; c[at:at + q] = w * N.c @ new; c[at + q:at + q + N.m] = w * N.Lam
        U = np.zeros((N.m, tot)); U[:, :len(P)] = pre; U[:, at:at + q] = new; U[:, at + q:at + q + N.m] = -np.eye(N.m); Aub.append(U); bub.append(R)
        E = np.zeros((len(arr), tot)); E[:, :len(P)] = arr; E[:, at:at + q] = -use; Aeq.append(E); beq.append(np.zeros(len(arr))); at += q + N.m
    D = np.zeros((len(N.b), tot))
    for h, (k, p) in enumerate(P): D[k, h] = 1
    s = linprog(c, np.vstack(Aub), np.concatenate(bub), np.vstack(Aeq + [D]), np.concatenate(beq + [N.b.max(1)])); assert s.status == 0; return s.fun, s.x[:len(P)]
def best_for(N, R): old = N.C, N.memo; N.C, N.memo = R, {}; F = N.best(list(range(N.m)), N.b, None); N.C, N.memo = old; return F
def loop():
    """Part 2: a route with a cycle past a node with early news can be better than all routes without cycles."""
    ix, ro, c, C, at = build([("s", "d1", 1, 1, 1), ("s", "o", 1, 4, 1), ("o", "s", 1, 4, 1), ("o", "h", 1, 1, 1), ("h", "d1", 1, 4, 1), ("h", "d2", 1, 4, 1), ("o", "d2", 1, 1, 10)]); dem = np.zeros((2, len(ix))); dem[0, ix["s"]] = dem[1, ix["o"]] = 1; dem[0, ix["d1"]] = dem[1, ix["d2"]] = -1
    N = Net(len(ix), ro, c, C, dem, 100.); R = N.C.copy(); R[at["s", "d1"]] = 0; st = [(1., set(), N.C)] + [(.5, {v for v in range(N.n) if N.D[v, ix["s"]] <= t}, R) for t in range(3)]; way = lambda *v: tuple(at[a, b][0] for a, b in zip(v, v[1:]))
    P = [(k, p) for k, a, b in ((0, "s", "d1"), (1, "o", "d2")) for p in paths(N, ix[a], ix[b])]; plain = advance(N, P, st)[0]; more, y = advance(N, P + [(1, way("o", "s", "o", "h", "d2"))], st); assert abs(plain - 30.5) < 1e-6 and more < 25.5 + 1e-6 and y[-1] > .5
    print(f"routes chosen in advance: weighted cost {plain:.1f} without cycles, {more:.1f} with a cycle past the closing road")
def networks():
    r = np.random.default_rng(8); q, g, strict, worse, rounds = [], [], 0, 0, 0
    for case in range(12):
        n = int(r.integers(6, 8)); e = {(i, (i + 1) % n) for i in range(n)} | {((i + 1) % n, i) for i in range(n)}
        while len(e) < 2 * n + 4: a, b = map(int, r.integers(0, n, 2)); e |= {(a, b)} if a != b else set()
        ro = sorted(e); dem = np.zeros((2, n)); p = r.permutation(n); dem[0, p[0]], dem[0, p[1]] = 2, -2; dem[1, p[2]], dem[1, p[3]] = 1.5, -1.5
        N = Net(n, ro, r.uniform(1, 2, len(ro)), r.uniform(1, 2.5, len(ro)), dem, 9.); al = list(range(N.m)); X = N.best(al, N.b, None); x = split(N, X); D = int(N.D.max()) + 1; T = random_tree(N, r); used = np.flatnonzero(X.sum(0) > 1e-6); P = [(k, p) for k in range(2) for p in paths(N, int(np.argmax(N.b[k])), int(np.argmin(N.b[k])))]; states = [(1., set(), N.C)]; loss = [0., 0.]
        for z in used:
            shut = N.C.copy(); shut[z] = 0; Y = N.best(al, N.b, z); opt = N.val(Y, al, shut)
            big = N.C.copy(); big[z] *= r.uniform(0, 3); low = N.val(np.vstack([best_for(N, big)]), al, big); f = [first(N, x, {v for v in range(n) if N.D[v, ro[z][0]] <= t}, big) - low for t in range(D + 1)]; assert abs(f[-1]) < 1e-6 and min(f) > -1e-6 and all(b < a + 1e-6 for a, b in zip(f, f[1:])) and f[0] < N.val(X, al, big) - low + 1e-6  # any new capacity, also a larger one
            for t in range(D + 1):
                know = {v for v in range(n) if N.D[v, ro[z][0]] <= t}; me = first(N, x, know, shut) - opt; ball = N.mixed(X, N.circle(z, t), z, shut) - opt; tree = N.val(rule(N, T, z, t, False, X, Y), al, shut) - opt; rounds += 1
                assert -1e-6 < me < ball + 1e-6 and ball < tree + 1e-6 and (t < D or me < 1e-6); strict += me < ball - 1e-6; loss[0] += me; loss[1] += ball
                for _ in range(3):  # random rules: every informed node may replace the rest of the route
                    F = np.zeros(N.m)
                    for k, p, y in x:
                        for share in r.dirichlet(np.ones(3)):
                            d = int(np.argmin(N.b[k])); v = int(np.argmax(N.b[k])); rest = list(p); hop = 0
                            while v != d:
                                if v in know and hop < 9 and r.random() < .6: alt = list(paths(N, v, d)); rest = list(alt[int(r.integers(len(alt)))])
                                i = rest.pop(0); F[i] += y * share; v = ro[i][1]; hop += 1
                    assert N.c @ F + 9. * np.maximum(0, F - shut).sum() - opt >= me - 1e-6; worse += 1
                if t < D: states.append((.02, know, shut))
        q.append(loss)
        val = lambda x: sum(w * first(N, x, know, R) for w, know, R in states); least, y = advance(N, P, states); mine = [(k, p, a) for (k, p), a in zip(P, y) if a > 1e-9]; assert abs(val(mine) - least) < 1e-5 and least < val(x) + 1e-6
        base = N.val(X, al, N.C) + sum(w * N.val(N.best(al, N.b, int(np.flatnonzero(R != N.C)[0])), al, R) for w, k, R in states[1:]); g.append((val(x) - base, least - base))
        for _ in range(4):
            o = []
            for k in range(2): h = [j for j, a in enumerate(P) if a[0] == k]; o += [(k, P[j][1], a * N.b[k].max()) for j, a in zip(h, r.dirichlet(np.full(len(h), .1)))]
            assert val(o) >= least - 1e-6
    g = np.array(g); print(f"12 random networks, every used road, {rounds} rounds: first informed node never above the circles or a tree, strictly below the circles in {strict}; {worse} random rules with the same routes never below it; total loss of the first informed node {sum(a for a, b in q):.1f}, of the circles {sum(b for a, b in q):.1f}; at least halved in {sum(a < b / 2 for a, b in q if b > 1e-4)} of {sum(b > 1e-4 for a, b in q)} networks in which the circles lose anything"); print(f"routes chosen in advance (weight 0.02 per round after a closure): without cycles, mean excess {g[:, 1].mean():.3f} against {g[:, 0].mean():.3f} with the best flow for open roads, lower in {sum(g[:, 1] < g[:, 0] - 1e-6)} of 12")
def build(ways):
    """Network from ways (name of start, name of end, number of roads, capacity, cost of the way)."""
    ix, ro, C, c, at = {}, [], [], [], {}
    for a, b, k, cap, cost in ways:
        v = [a] + [(a, b, j) for j in range(1, k)] + [b]
        for u, w in zip(v, v[1:]): ro.append((ix.setdefault(u, len(ix)), ix.setdefault(w, len(ix)))); C.append(cap); c.append(cost / k)
        at[a, b] = list(range(len(ro) - k, len(ro)))
    return ix, ro, c, C, at
def signposts():
    for K, Lam in ((3, 8.), (6, .5)):
        ix, ro, c, C, at = build([("s1", "w1", 1, 4, 3), ("s2", "w2", 1, 4, 3), ("s1", "p", K, 1, 1), ("s2", "p", K, 1, 1), ("s1", "q'", K, 4, 2), ("s2", "q", K, 4, 2), ("p", "q", 1, 4, 1), ("p", "q'", 1, 4, 1), ("q", "h", 1, 1, 1), ("q'", "h'", 1, 1, 1)] + [(v, "b", K, 4, 1) for v in ("w1", "w2", "h", "h'")])
        dem = np.zeros((2, len(ix))); dem[0, ix["s1"]] = dem[1, ix["s2"]] = 2; dem[:, ix["b"]] = -2; N = Net(len(ix), ro, c, C, dem, Lam); al = list(range(N.m)); x = split(N, sum_z(N, at)); assert all(N.D[ix["p"], ix[s]] == K for s in ("s1", "s2"))
        lo = []
        for y in np.linspace(0, 1, 21):  # p sends the fraction y to q'; all others may do what they like
            for z in ("s1", "w1"), ("s2", "w2"):
                R = N.C.copy(); R[at[z]] = 0; E = np.zeros((2, 3 * N.m)); i, j = at["p", "q'"][0], at["p", "q"][0]
                for k in range(2): E[k, k * N.m + i], E[k, k * N.m + j] = 1 - y, -y
                s = linprog(np.r_[np.tile(N.c, 2), np.full(N.m, Lam)], np.hstack([np.eye(N.m)] * 2 + [-np.eye(N.m)]), R, np.vstack([np.hstack([np.kron(np.eye(2), N.B), np.zeros((2 * N.n, N.m))]), E]), np.r_[dem.ravel(), 0, 0]); lo.append(s.fun - 4 * 4)
        lo = np.array(lo).reshape(-1, 2); assert np.allclose(lo[:, 0], Lam * np.linspace(0, 1, 21)) and np.allclose(lo.sum(1), Lam)
        for z in ("s1", "w1"), ("s2", "w2"): R = N.C.copy(); R[at[z]] = 0; assert abs(first(N, x, {ix[z[0]]}, R) - 16) < 1e-6
        print(f"signposts, N = {K}, Lam = {Lam}: least excess of both closures together {lo.sum(1).min():.3f} per round for every division at p, none for each closure alone with its own division, none with routes")
        ix, ro, c, C, at = build([("a", "b", 1, 1, 3), ("a", "l", K, 1, 1), ("a", "r", K, 1, 1), ("l", "l'", 1, 1, 1), ("r", "r'", 1, 1, 1), ("l'", "b", K, 1, 1), ("r'", "b", K, 1, 1)]); dem = np.zeros((1, len(ix))); dem[0, ix["a"]], dem[0, ix["b"]] = 1, -1; N = Net(len(ix), ro, c, C, dem, Lam); assert N.D[ix["a"], ix["l"]] == N.D[ix["a"], ix["r"]] == K; m = N.m; R = np.array([C, C], float)
        for h, z in enumerate((("l", "l'"), ("r", "r'"))): R[h, at["a", "b"]] = R[h, at[z]] = 0
        s = linprog(np.r_[2 * N.c, np.full(2 * m, Lam)], np.vstack([np.hstack([np.eye(m), -np.eye(m), 0 * np.eye(m)]), np.hstack([np.eye(m), 0 * np.eye(m), -np.eye(m)])]), R.ravel(), np.hstack([N.B, np.zeros((N.n, 2 * m))]), dem[0]); assert abs(s.fun - 6 - Lam) < 1e-6 and all(abs(first(N, [(0, (0,), 1.)], {ix["a"]}, q) - 3) < 1e-6 for q in R); print(f"two closures at once: least excess of both cases together {s.fun - 6:.3f} per round, none in each case alone")
def unknown():
    """Part 5: the numbers of the proof from the network itself."""
    for m, K in ((3, 4), (4, 3)):
        W = [("s", "s'", 1, 1, 1), ("s'", "b", K, m, 1)]
        for i in range(m): W += [(f"u{i}", f"o{i}", 1, m, 1), (f"o{i}", f"w{i}", 1, m, 1), (f"w{i}", "b", K, m, 1), (f"u{i}", "s", K, m, 2), (f"u{i}", "b", K, m, 5)]
        ix, ro, c, C, at = build(W); dem = np.zeros((m, len(ix)))
        for i in range(m): dem[i, ix[f"u{i}"]] = 1; dem[i, ix["b"]] = -1
        N = Net(len(ix), ro, c, C, dem, 3.); al = list(range(N.m)); D = N.D; hear = {j: min(1 + min(D[ix[v], ix[f"u{j}"]] for v in ("s", "s'", "b")) for i in range(m) if i != j) for j in range(m)}
        assert all(D[ix[f"u{i}"], ix[f"u{j}"]] >= 2 * K and D[ix[f"u{j}"], ix[f"o{i}"]] <= 2 * K + 1 for i in range(m) for j in range(m) if i != j) and min(hear.values()) == K + 1
        way = lambda i, k: {"own": at[f"u{i}", f"o{i}"] + at[f"o{i}", f"w{i}"] + at[f"w{i}", "b"], "shared": at[f"u{i}", "s"] + at["s", "s'"] + at["s'", "b"], "private": at[f"u{i}", "b"]}[k]
        def cost(shut, mix):
            F = np.zeros((1, N.m)); R = N.C.copy()
            for i in range(m):
                for k, y in mix[i].items(): F[0, way(i, k)] += y
                if i in shut: R[at[f"o{i}", f"w{i}"]] = 0
            s = linprog(np.r_[np.tile(N.c, m), np.full(N.m, 3.)], np.hstack([np.eye(N.m)] * m + [-np.eye(N.m)]), R, np.hstack([np.kron(np.eye(m), N.B), np.zeros((m * N.n, N.m))]), dem.ravel()); return N.val(F, al, R) - s.fun
        own, pri, sha = {"own": 1.}, {"private": 1.}, {"shared": 1.}; r = np.random.default_rng(m)
        assert abs(cost({0}, [own] * m) - 2) < 1e-6 and abs(cost({0}, [sha] + [own] * (m - 1))) < 1e-6 and all(abs(cost(set(range(j)), [own] * m) - j - 1) < 1e-6 and abs(cost(set(range(j)), [pri] * j + [own] * (m - j)) - 1) < 1e-6 for j in range(1, m + 1))
        for _ in range(40): M = [dict(zip(("own", "shared", "private"), r.dirichlet(np.ones(3) * .5))) for _ in range(m)]; X = sum(a["shared"] for a in M); assert cost({0}, M) >= 1 - M[0]["shared"] - 1e-6 and cost(set(range(m)), M) >= 2 * (X - 1) - 1e-6
    print("unknown number of closures: excess of all pure plans and both lower bounds hold for m = 3, 4; nobody hears of another closure before round N + 1")
def sum_z(N, at): F = np.zeros((2, N.m)); F[0, at["s1", "w1"] + at["w1", "b"]] = 2; F[1, at["s2", "w2"] + at["w2", "b"]] = 2; return F
if __name__ == "__main__": signposts(); unknown(); loop(); networks()
