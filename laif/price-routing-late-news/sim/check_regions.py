"""Checks for README.md, Theorems 6 and 7: tables passed up and down a tree of regions, safe step, instability threshold, changing demand."""
import numpy as np
from scipy.optimize import linprog, minimize
INF = np.inf
def smin(x, th):  # soft minimum
    x = [v for v in x if v < INF]
    return -np.logaddexp.reduce([-th * v for v in x]) / th if x else INF
def dag(r, h, n):
    """n nodes per rank 1..h, node 0 = destination; roads also skip ranks. Every node has a road to the next lower rank, so its rank is exact."""
    rank = np.r_[0, np.repeat(np.arange(1, h + 1), n)]; ro = []
    for v in range(1, len(rank)):
        low = [u for u in range(len(rank)) if rank[u] == rank[v] - 1]; other = [u for u in range(len(rank)) if rank[u] < rank[v] - 1]
        out = set(r.choice(low, min(len(low), 2), replace=False)) | {u for u in other if r.random() < .25 / h}
        ro += [(v, u) for u in sorted(out)]
    return rank, np.array(ro), r.uniform(1, 4, len(ro))
def flat(N, th, p, w):
    """Consistent values and flow for the prices p, node by node."""
    rank, ro, c = N; V = np.zeros(len(rank)); order = np.argsort(rank, kind="stable")[1:]
    out = {v: np.flatnonzero(ro[:, 0] == v) for v in order}
    for v in order: V[v] = smin([c[a] + p[a] + V[ro[a, 1]] for a in out[v]], th)
    return V, load(N, th, p, w, V)
def load(N, th, p, w, V):
    rank, ro, c = N; f, F = w.astype(float).copy(), np.zeros(len(ro))
    for v in np.argsort(-rank, kind="stable")[:-1]:
        o = np.flatnonzero(ro[:, 0] == v); x = c[o] + p[o] + V[ro[o, 1]]; e = np.exp(-th * (x - x.min())); F[o] = f[v] * e / e.sum(); np.add.at(f, ro[o, 1], F[o])
    return F
class Tree:
    """Regions as intervals of ranks. Each region only reads what its parts and its parent sent one round earlier."""
    def __init__(s, N, th, q, src):
        s.N, s.th, rank = N, th, N[0]; s.lev = [[(1, rank.max())]]; s.kids = {}
        while any(a < b for a, b in s.lev[-1]):
            nxt = []
            for a, b in s.lev[-1]:
                parts = [(int(x[0]), int(x[-1])) for x in np.array_split(np.arange(a, b + 1), min(q, b - a + 1))]
                s.kids[a, b, len(s.lev) - 1] = parts; nxt += parts
            s.lev.append(nxt)
        inside = lambda I: (rank >= I[0]) & (rank <= I[1]); ro = N[1]; s.entry, s.exit = {}, {}
        for L in s.lev:
            for I in L:
                m = inside(I); a = m[ro[:, 0]]; b = m[ro[:, 1]]
                s.entry[I] = sorted(set(ro[~a & b, 1]) | {v for v in src if m[v]}); s.exit[I] = sorted(set(ro[a & ~b, 1]))
        s.up, s.down = {}, {}
    def round(s, p):
        """One round with present prices p: all messages move one level. Returns the head values that arrive at the nodes now, or None."""
        N, th, l = s.N, s.th, len(s.lev) - 1; up, down = {}, {}
        for I in s.lev[l]:
            up[I, l] = {(v, x): smin([N[2][a] + p[a] for a in np.flatnonzero((N[1][:, 0] == v) & (N[1][:, 1] == x))], th) for v in s.entry[I] for x in s.exit[I]}
        for j in range(l - 1, -1, -1):
            for I in s.lev[j]:
                K = s.kids[I + (j,)]
                if not all((C, j + 1) in s.up for C in K): continue
                T = {(x, y): 0.0 if x == y else INF for x in s.exit[I] for y in s.exit[I]}  # from low rank to high
                for C in K:
                    M = s.up[C, j + 1]; new = {(v, y): smin([M[v, x] + T.get((x, y), INF) for x in s.exit[C]], th) for v in s.entry[C] for y in s.exit[I]}
                    T.update(new)
                up[I, j] = {(v, y): T[v, y] for v in s.entry[I] for y in s.exit[I]}
        # way down: region I at level j knows V of its exits and, kept from the way up, the tables of its parts of the same pass
        s.hist = [s.up] + getattr(s, "hist", [])[:2 * l]
        for j in range(l):
            for I in s.lev[j]:
                V = {0: 0.0} if j == 0 else s.down.get((I, j)); age = 2 * j  # the parts' tables in use now arrived 2j rounds earlier
                if V is None or len(s.hist) <= age or not all((C, j + 1) in s.hist[age] for C in s.kids[I + (j,)]): continue
                V = dict(V)
                for C in s.kids[I + (j,)]:
                    M = s.hist[age][C, j + 1]
                    for v in s.entry[C]: V[v] = smin([M[v, x] + V[x] for x in s.exit[C]], th)
                for C in s.kids[I + (j,)]: down[C, j + 1] = {x: V[x] for x in s.exit[C]}
        s.up, s.down = up, down
        if l == 0: return {I: {0: 0.0} for I in s.lev[0]}
        return None if not all((I, l) in down for I in s.lev[l]) else {I: down[I, l] for I in s.lev[l]}
r = np.random.default_rng(6)
# 1. the pass gives the exact values, of prices exactly 2 ceil(log_q h) rounds old
worst = 0.0
for case in range(30):
    h, n, q, th = int(r.integers(1, 10)), int(r.integers(1, 4)), int(r.choice([2, 3, 4])), float(r.choice([.3, 1, 3]))
    N = dag(r, h, n); src = [v for v in range(1, len(N[0])) if r.random() < .5] or [len(N[0]) - 1]; T = Tree(N, th, q, src)
    l = next(j for j in range(99) if q ** j >= h); assert len(T.lev) - 1 == l, (h, q, len(T.lev) - 1, l)
    P = [r.uniform(0, 5, len(N[1])) for _ in range(2 * l + 4)]; got = 0
    for k, p in enumerate(P):
        out = T.round(p)  # messages sent in this round arrive in the next one
        if out is None or l == 0: continue
        V = flat(N, th, P[k - 2 * l + 1], np.zeros(len(N[0])))[0]; got += 1
        worst = max([worst] + [abs(x - V[v]) for D in out.values() for v, x in D.items()])
    assert l == 0 or got == 5, (got, l)
assert worst < 1e-9, worst
print("tables passed up and down give the exact values, largest difference", f"{worst:.1e}")
# 2. convergence to the capped optimum just below the safe step; error bound
gapw, far = -9.0, 0.0
for case in range(8):
    h, n, th = int(r.integers(2, 5)), 2, float(r.choice([.3, 1])); N = dag(r, h, n); rank, ro, c = N; M = len(ro)
    w = np.where(rank > 0, r.uniform(0, 5, len(rank)), 0); W = w.sum(); R = W * r.uniform(-.05, .5, M); Lam = 3.0; A = int(r.choice([1, 4, 6])); L = th * h * W; gam = .99 / (L * (A + .5))
    hist, s = [np.zeros(M)] * (A + 1), []
    for k in range(60000):  # prices that tend to a bound do so slowly
        d = A if case % 2 else int(r.integers(0, A + 1)); F = flat(N, th, hist[d], w)[1]
        if k < 60: e = np.linalg.norm(F - flat(N, th, hist[0], w)[1]); assert e <= L * sum(s[-A:]) + 1e-9
        new = np.clip(hist[0] + gam * (F - R), 0, Lam); s.append(np.linalg.norm(new - hist[0])); hist = [new] + hist[:-1]
        if k > 60 and max(s[-A - 1:]) < 1e-3 * gam * W: break
    def neg(p): V, f = flat(N, th, p, w); return (p @ R - w @ V) / W, (R - f) / W  # the dual function, maximized on its own from another start
    o = minimize(neg, np.full(M, Lam / 2), jac=True, bounds=[(0, Lam)] * M, method="L-BFGS-B", options=dict(maxiter=5000, ftol=1e-15, gtol=1e-10)); far = max(far, np.abs(F - flat(N, th, o.x, w)[1]).max() / W)
    B = np.array([(ro[:, 0] == v) * 1. - (ro[:, 1] == v) for v in range(1, len(rank))])
    lp = linprog(np.r_[c, np.full(M, Lam)], np.c_[np.eye(M), -np.eye(M)], R, np.c_[B, 0 * B], w[1:]); paths = np.ones(len(rank))
    for v in np.argsort(rank, kind="stable")[1:]: paths[v] = paths[ro[ro[:, 0] == v, 1]].sum()
    gapw = max(gapw, (c @ F + Lam * np.maximum(0, F - R).sum() - lp.fun) / W - np.log(paths.max()) / th); assert lp.status == 0 and max(s[-A - 1:]) < 1e-3 * gam * W, (case, s[-1] / gam / W)
assert gapw <= 0 and far < .01, (gapw, far)
print("safe step: converged; cost gap minus log(Pi)/theta (must be <= 0):", round(gapw, 3), "; distance to F* / W at most", f"{far:.1e}")
# 3. instability threshold, and comparison with Theorem 2
rad = lambda A, c: np.abs(np.roots(np.r_[1, -1, np.zeros(A - 1), c] if A else [1, c - 1])).max()
for A in (0, 1, 2, 4, 6, 8, 12):
    t = 2 * np.sin(np.pi / (4 * A + 2)); assert rad(A, .99 * t) < 1 < rad(A, 1.01 * t) and all(rad(A, f * t) > 1 for f in (1.5, 3, 10)), A
for h in (4, 16, 64, 256):
    A = 2 * next(j for j in range(99) if 4 ** j >= h); a, b = 8 * np.sin(np.pi / (4 * A + 2)) / h, 8 * np.sin(np.pi / (2 * h)) ** 2
    print(f"h {h:3d}: unstable above gam th W = {a:.5f} with regions (q = 4, age {A}), {b:.5f} hop by hop, ratio {a / b:.2f}; safe with regions {1 / (h * (A + .5)):.5f}")
def swing(h, A, x, th=3.0, W=20.0):  # network of Theorem 2, x = gam th W h, prices A rounds old
    gam, lam = x / (th * W * h), [np.r_[np.full(h, .5 / h) + 1e-3, 0]] * (A + 1); out = []  # last entry unused
    for k in range(6000):
        f = W / (1 + np.exp(th * (lam[A][:h].sum() - .5))); out.append(f); lam = [np.r_[np.maximum(0, lam[0][:h] + gam * (f - W / 2)), 0]] + lam[:-1]
    return np.ptp(out[-500:]) / W
for h, A in ((3, 4), (4, 2), (16, 4)):
    t = 8 * np.sin(np.pi / (4 * A + 2)); a, b = swing(h, A, .9 * t), swing(h, A, 1.1 * t); assert a < 1e-3 < .02 < b, (h, A, a, b)
for h, lo, hi in ((4, .5, .55), (16, 1.1, 1.2), (64, 3.1, 3.2), (256, 9.5, 9.6)):
    A = 2 * next(j for j in range(99) if 4 ** j >= h); assert lo < np.sin(np.pi / (4 * A + 2)) / h / np.sin(np.pi / (2 * h)) ** 2 < hi
for l in range(1, 5):  # messages in every m-th round: ages
    for m in range(1, 7):
        age = {k - max(n * m for n in range(k // m + 1) if (n + 2 * l - 1) * m + 1 <= k) for k in range(4 * l * m, 9 * l * m)}; assert max(age) == 2 * l * m, (l, m)
# 4. Theorem 7
for T in (1000, 200, 40, 10):
    h, th, Lam, K, A = 3, 1.0, 3.0, 1000, 4; N = dag(r, h, 2); rank, ro, c = N; M = len(ro); base = np.where(rank == h, 5.0, 0.0); W = 10.0; cap = W * r.uniform(.1, .8, M); ph = r.uniform(0, 6, M)
    ws = [base * (.6 + .4 * np.sin(2 * np.pi * k / T)) for k in range(K)]; Rs = [cap * (.8 + .2 * np.sin(2 * np.pi * k / T + ph)) for k in range(K)]
    G, gam = W, .5 / (th * W * h * (A + .5)); hist, ex = [np.zeros(M)] * (A + 1), []; B = np.array([(ro[:, 0] == v) * 1. - (ro[:, 1] == v) for v in range(1, len(rank))])
    for k in range(K):
        F = flat(N, th, hist[A], ws[k])[1]; assert np.abs(F - Rs[k]).max() <= G
        o = linprog(np.r_[c, np.full(M, Lam)], np.c_[np.eye(M), -np.eye(M)], Rs[k], np.c_[B, 0 * B], ws[k][1:]).fun
        ex.append(c @ F + Lam * np.maximum(0, F - Rs[k]).sum() - o); hist = [np.clip(hist[0] + gam * (F - Rs[k]), 0, Lam)] + hist[:-1]
    Vm = h * (4 + Lam) + 3; ent = W * np.log(4 ** h) / th; Var = sum(Vm * np.abs(ws[k + 1] - ws[k]).sum() + Lam * np.abs(Rs[k + 1] - Rs[k]).sum() for k in range(K - 1))
    bound = ent + (M ** .5 * (Lam + gam * G) + 1 / th) * (2 * (W * Vm + ent + Var) / (gam * K)) ** .5
    assert min(ex) > -1e-6 and np.mean(ex) <= bound; print(f"period {T:4d}: average excess {np.mean(ex) / W:.2f}, bound {bound / W:.1f} per vehicle")
