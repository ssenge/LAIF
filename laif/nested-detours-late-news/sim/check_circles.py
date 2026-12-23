"""Checks for README.md, Theorem 6: the rule of nested regions simulated round by round against the formulas, random trees, and all steps of the bound on street grids."""
import math, sys
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
class Net:
    def __init__(s, n, ro, c, C, dem, Lam):
        s.n, s.ro, s.c, s.C, s.b, s.Lam, s.m = n, ro, np.array(c, float), np.array(C, float), np.array(dem, float), Lam, len(ro); s.memo = {}
        s.B = np.zeros((n, s.m)); s.D = np.full((n, n), 10 ** 6); np.fill_diagonal(s.D, 0)
        for i, (a, b) in enumerate(ro): s.B[a, i] += 1; s.B[b, i] -= 1; s.D[a, b] = s.D[b, a] = 1
        for k in range(n): s.D = np.minimum(s.D, s.D[:, [k]] + s.D[[k], :])
    def best(s, I, beta, z, prefer=()):
        """Best flow (destination x road of I) with border plan beta, road z closed (None: all open); a flow in prefer is taken if it is best."""
        R = s.C.copy()
        if z is not None: R[z] = 0
        key = (tuple(I), beta.round(7).tobytes(), z if z in I else None)
        if key not in s.memo:
            K, k, B = len(beta), len(I), sp.csr_matrix(s.B[:, I]); x = linprog(np.r_[np.tile(s.c[I], K), np.full(k, s.Lam)], sp.hstack([sp.hstack([sp.eye(k)] * K), -sp.eye(k)]).tocsr(), R[I], sp.hstack([sp.block_diag([B] * K), sp.csr_matrix((K * s.n, k))]).tocsr(), beta.ravel(), method="highs-ds"); assert x.status == 0; s.memo[key] = x.x[:K * k].reshape(K, k), x.fun
        x, f = s.memo[key]
        for p in prefer:
            q = p[:, I]
            if np.allclose(q @ s.B[:, I].T, beta, atol=1e-7) and s.val(q, I, R) < f + 1e-7: return q
        return x
    def val(s, F, I, R): y = F.sum(0); return s.c[I] @ y + s.Lam * np.maximum(0, y - R[I]).sum()
    def age(s, I): V = sorted({v for a in I for v in s.ro[a]}); return max(s.D[v, s.ro[a][0]] for v in V for a in I)
    def circle(s, z, t): d = s.D[s.ro[z][0]]; return sorted({z} | {i for i, (a, b) in enumerate(s.ro) if max(d[a], d[b]) <= t})
    def mixed(s, F, I, z, R):
        """Excess part: best flow that agrees with F outside I and has its border plan on I."""
        G = F.copy(); G[:, I] = s.best(I, F[:, I] @ s.B[:, I].T, z); return s.val(G, list(range(s.m)), R)
def rule(N, T, z, t, opened, X, Y):
    """Planned flow of the nested regions t rounds after z closed (opened=False) or opened again."""
    F = np.zeros((len(N.b), N.m))
    def go(t_, beta):
        I, kids = t_; knows = N.age(I) <= t; closed = knows != opened; x = N.best(I, beta, z if closed else None, (Y,) if closed else (X,)); F[:, I] = x; pos = {a: i for i, a in enumerate(I)}
        for J in kids:
            if len(J[0]) > 1: go(J, x[:, [pos[a] for a in J[0]]] @ N.B[:, J[0]].T)
    go(T, N.b); return F
def random_tree(N, r):
    """Part 2: clusters of nodes level by level, regions = roads that start in a cluster."""
    order = r.permutation(N.n); b = 2 ** r.random(); D = N.D.max() + 1; top = next(i for i in range(60) if b * 2 ** (i - 1) >= D)
    def go(V, i):
        I = [a for a in range(N.m) if N.ro[a][0] in V]; P = {}
        if i == 0: return (I, [([a], []) for a in I]) if len(I) > 1 else (I, [])
        for v in V: P.setdefault(next(w for w in order if N.D[v, w] <= b * 2 ** (i - 2)), set()).add(v)
        kids = [go(U, i - 1) for U in P.values()]; kids = [k for k in kids if k[0]]
        assert len(I) < 2 or N.age(I) <= 2 ** (i + 1)
        return kids[0] if len(kids) == 1 else (I, kids)
    return go(set(range(N.n)), top)
def chain(T, z):
    out = [T[0]]
    while T[1]: T = next(k for k in T[1] if z in k[0]); out.append(T[0])
    return [I for I in out if len(I) > 1]
def street(m, Lam):
    ro = [(i * m + j, k * m + l) for i in range(m) for j in range(m) for k, l in ((i, j + 1), (i, j - 1), (i + 1, j), (i - 1, j)) if 0 <= k < m and 0 <= l < m]; b = np.zeros((m * m, m * m))
    for u, v in ro: b[v, u] += 1; b[v, v] -= 1
    return Net(m * m, ro, [1.] * len(ro), [1.5] * len(ro), b, Lam), [i for i, (u, v) in enumerate(ro) if not (u // m == v // m and u // m in (0, m - 1)) and not (u % m == v % m and u % m in (0, m - 1))]
def losses():
    r = np.random.default_rng(5); ratio = []
    for case in range(24):
        n = int(r.integers(6, 10)); e = {(i, (i + 1) % n) for i in range(n)} | {((i + 1) % n, i) for i in range(n)}
        while len(e) < 3 * n: a, b = map(int, r.integers(0, n, 2)); e |= {(a, b)} if a != b and min((a - b) % n, (b - a) % n) <= 3 else set()
        ro = sorted(e); dem = np.zeros((2, n)); p = r.permutation(n); dem[0, p[0]], dem[0, p[1]] = 2, -2; dem[1, p[2]], dem[1, p[3]] = 1.5, -1.5; N = Net(n, ro, r.uniform(1, 2, len(ro)), r.uniform(1, 2.5, len(ro)), dem, 9.); al = list(range(N.m)); X = N.best(al, N.b, None); T = random_tree(N, r)
        z = int(np.argmax(X.sum(0) + r.random(N.m))); Y = N.best(al, N.b, z); shut = N.C.copy(); shut[z] = 0; tot = [0., 0.]
        for opened, F0, R in ((False, X, shut), (True, Y, N.C)):
            opt = N.val(X if opened else Y, al, R)
            for t in range(N.D.max() + 2):
                got = N.val(rule(N, T, z, t, opened, X, Y), al, R) - opt; I = next((I for I in chain(T, z) if N.age(I) <= t), [z]); f = lambda S: N.mixed(F0, S, None if opened else z, R) - opt
                assert abs(got - f(I)) < 1e-6, (case, t, got, f(I)); ball = f(N.circle(z, t)); assert -1e-7 < ball < got + 1e-6; tot[0] += ball; tot[1] += got
        if tot[0] > 1e-6: ratio.append(tot[1] / tot[0])
    print(f"random networks: formulas hold in every round of 24 closures; nested regions / circles between {min(ratio):.2f} and {max(ratio):.2f}, mean {np.mean(ratio):.2f}")
    N, inner = street(4, 8.); al = list(range(N.m)); X = N.best(al, N.b, None); z = next(i for i in inner if N.ro[i] == (5, 6)); shut = N.C.copy(); shut[z] = 0; Y = N.best(al, N.b, z); opt = N.val(Y, al, shut); assert abs(opt - N.m - 2) < 1e-6
    s = [N.mixed(X, N.circle(z, t), z, shut) - opt for t in range(4)]; q = [N.mixed(Y, N.circle(z, t), None, N.C) - N.m for t in range(4)]; assert np.allclose(s, [6, 6, 0, 0]) and np.allclose(q, [2, 2, 0, 0]); print("grid 4 x 4, inner road: excess of the circles after closing", np.round(s, 3) + 0., "after opening", np.round(q, 3) + 0.)
    for _ in range(25):  # sets with at most one other road out of u, or into u'
        I = {z} | {a for a in al if r.random() < .7}; u, v = N.ro[z]; side = [a for a in I if a != z and (N.ro[a][0] == u if r.random() < .5 else N.ro[a][1] == v)]; side = [a for a in al if a != z and N.ro[a][0] == u] if r.random() < .5 else [a for a in al if a != z and N.ro[a][1] == v]; I = sorted(I - set(side[1:])); assert N.mixed(X, I, z, shut) - opt >= 2 - 1e-6
    print("grid: 25 sets with at most one other road at an end of z have excess >= Lam/2 - 2")
def trees():
    """All counting steps of part 3 for several trees on grids, with ages from the coordinates."""
    r = np.random.default_rng(6)
    def halves(V):
        if len(V) == 1: return []
        P = np.array([divmod(v, m) for v in V]); k = int(np.ptp(P[:, 1]) > np.ptp(P[:, 0])); o = np.argsort(P[:, k], kind="stable"); h = len(V) // 2; return [[V[q] for q in o[:h]], [V[q] for q in o[h:]]]
    for m in (12, 32):
        ro = np.array([(i * m + j, k * m + l) for i in range(m) for j in range(m) for k, l in ((i, j + 1), (i, j - 1), (i + 1, j), (i - 1, j)) if 0 <= k < m and 0 <= l < m]); x, y = np.divmod(np.arange(m * m), m); hor = x[ro[:, 0]] == x[ro[:, 1]]
        rim = (hor & np.isin(x[ro[:, 0]], (0, m - 1))) | (~hor & np.isin(y[ro[:, 0]], (0, m - 1))); inner = ~rim; assert inner.sum() == 4 * (m - 1) * (m - 2)
        def age(I): S = ro[I, 0]; V = np.unique(ro[I]); return int(max((g[V].max() - g[S].min(), g[S].max() - g[V].min())[k] for g in (x + y, x - y) for k in (0, 1)))
        def by_nodes(split):  # regions = roads that start in a cluster
            def go(V):
                yield np.flatnonzero(np.isin(ro[:, 0], V))
                for U in split(V): yield from go(U)
            return go(list(range(m * m)))
        def frt():
            order, b, D = r.permutation(m * m), 2 ** r.random(), 2 * m - 1; lev = np.zeros(m * m, int)
            for i in range(next(i for i in range(60) if b * 2 ** (i - 1) >= D) - 1, -1, -1):
                first = np.array([order[np.argmax(np.abs(x[order] - x[v]) + np.abs(y[order] - y[v]) <= b * 2 ** (i - 1))] for v in range(m * m)]); _, lev = np.unique(lev * m * m + first, return_inverse=True); g = np.argsort(lev[ro[:, 0]], kind="stable")
                for I in np.split(g, np.flatnonzero(np.diff(lev[ro[g, 0]])) + 1): assert age(I) <= 2 ** (i + 1); yield I
        def chess():  # blocks of the black squares, both directions, then squares of 3 x 3 blocks and so on
            cx, cy = np.minimum(x[ro[:, 0]], x[ro[:, 1]]), np.minimum(y[ro[:, 0]], y[ro[:, 1]]); bx, by = np.where(hor & ((cx + cy) % 2 == 1), cx - 1, cx), np.where(~hor & ((cx + cy) % 2 == 1), cy - 1, cy); w = 1
            while w < m: k = (bx + 1) // w * (4 * m) + (by + 1) // w; g = np.argsort(k, kind="stable"); yield from np.split(g, np.flatnonzero(np.diff(k[g])) + 1); w *= 3
        for name, regions in (("halved squares", by_nodes(halves)), ("random", frt()), ("chessboard", chess())):
            regions = list(regions); wait = np.full(len(ro), 2 * m - 1); reg = [(age(I), I) for I in regions if len(I) > 1] + [(age(np.arange(len(ro))), np.arange(len(ro)))]; tight = 0
            for A, I in sorted(reg, key=lambda t: -t[0]):
                S, E = ro[I, 0], ro[I, 1]; T = np.bincount(S, minlength=m * m) >= 3; H = np.bincount(E, minlength=m * m) >= 3; ok = T[S] & H[E]; assert max(T.sum(), H.sum()) <= 2 * A * A + 2 * A + 1
                for line, d in ((x, hor[I]), (y, ~hor[I])):
                    n = np.bincount(line[T], minlength=m) + np.bincount(line[H], minlength=m); e = np.bincount(line[S[ok & d]], minlength=m); assert (e <= np.maximum(n - 1, 0)).all(); tight += (e == n - 1).sum()
                wait[I[ok]] = np.minimum(wait[I[ok]], A)
            for A in range(1, 2 * m - 1): assert (wait <= A).sum() <= (4 - 2 / (5 ** .5 * A)) * m * m
            bad = [(wait[inner] > t).mean() for t in range(2, 2 * m)]; low = 1 + 2 * sum(bad) / 16; assert low >= 1 + (math.log(m / 27) - 1) / 72; print(f"grid {m} x {m}, {name}: mean rounds until three roads at both ends are in one region {wait[inner].mean():.2f}, so loss of the regions / circles at least {low:.2f}; row and column bound attained {tight} times", flush=True)
    N, _ = street(4, 8.); at = lambda V: [i for i, (a, b) in enumerate(N.ro) if a in V and b in V]; assert (N.age(list(range(N.m))), N.age(at({0, 1, 4, 5})), N.age([i for i, e in enumerate(N.ro) if e[0] == 5])) == (6, 2, 1)  # ages by hand
if __name__ == "__main__": {"losses": losses, "trees": trees}[sys.argv[1]]()
