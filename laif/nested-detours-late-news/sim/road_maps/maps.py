"""Rerouting with late news on road networks, in the flow model of Theorem 3: total excess of one closing and one opening of roads.
Rules: first (first informed node, Theorem 8), circles (Theorem 6), merged (merged circles, Theorem 7), nested (tree of regions, Theorem 3), fixed (six areas under the whole network),
single (one plan for all with news as old as the network is large), centre (one centre, each node follows its newest instruction, which can send vehicles round in circles), centre_notes (one centre,
vehicles keep the newest plan of the nodes they have met). Circles and regions are counted by their planned flow, the others by their real one.
maps.py check | single NAME FIRST LAST: closures of single roads, by rank of their flow | batch NAME CLOSURES SEED...: random sets of roads that close and open together"""
import os, re, sys
from pathlib import Path
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
from scipy.sparse.linalg import spsolve
from scipy.sparse.csgraph import shortest_path

LEAF, AREAS = 20, 6  # roads in the smallest regions, number of areas


class World:
    def __init__(s, n, tail, head, cost, cap, dem, dests, ftn=0, seed=0):
        s.n, s.m, s.tail, s.head, s.cap, s.b, s.dests, s.ftn = n, len(tail), np.asarray(tail), np.asarray(head), np.asarray(cap, float), np.asarray(dem, float), list(dests), ftn
        s.C = len(dests); s.cost = np.asarray(cost, float) + 1e-5 * np.mean(cost) * np.random.default_rng(seed + 99).random(s.m)  # tiny shift: one best plan for all nodes
        s.D = shortest_path(sp.csr_matrix((np.ones(s.m), (s.tail, s.head)), (n, n)), directed=False, unweighted=True); s.hop = s.D[:, s.tail]  # node -> start of road
        s.B = sp.csr_matrix((np.r_[np.ones(s.m), -np.ones(s.m)], (np.r_[s.tail, s.head], np.r_[np.arange(s.m)] .tolist() * 2)), (n, s.m)); s.memo = {}; s.solved = 0
        s.no = np.array([(s.head < ftn) & (s.head != d) for d in dests])  # centroids are not passed through
        s.Lam = 0.0

    def best(s, I, beta, R, pi=None):
        """Best flow (commodity x road of I) with border plan beta (commodity x node) at capacities R[I]; with pi: least mean cost if road a is closed with probability pi[a], else has its full capacity."""
        if pi is not None: R = s.cap
        w = np.zeros(s.m) if pi is None else pi; key = (I.tobytes(), np.round(beta, 6).tobytes(), R[I].tobytes(), w[I].tobytes())
        if key in s.memo: return s.memo[key]
        use = np.flatnonzero(np.abs(beta).max(1) > 1e-9); X = np.zeros((s.C, len(I)))
        if len(use):
            V = np.unique(np.r_[s.tail[I], s.head[I]]); B = s.B[V][:, I]; k, c = len(I), len(use)
            y = linprog(np.r_[np.tile(s.cost[I] + s.Lam * w[I], c), s.Lam * (1 - w[I])], sp.hstack([sp.hstack([sp.eye(k)] * c), -sp.eye(k)]).tocsr(), R[I],
                        sp.hstack([sp.block_diag([B] * c), sp.csr_matrix((c * len(V), k))]).tocsr(), beta[use][:, V].ravel(),
                        np.c_[np.zeros(c * k + k), np.r_[np.where(s.no[use][:, I], 0, np.inf).ravel(), np.full(k, np.inf)]], method="highs-ds" if c * k < 5000 else "highs-ipm")
            assert y.status == 0, y.message
            X[use] = np.maximum(y.x[:c * k].reshape(c, k), 0); s.solved += 1
        if len(s.memo) > (400 if s.m > 200 else 20000): s.memo.pop(next(iter(s.memo)))
        s.memo[key] = X; return X

    def value(s, X, R):
        y = X.sum(0); return s.cost @ y + s.Lam * np.maximum(0, y - R).sum()

    def age(s, I): return int(s.hop[np.unique(np.r_[s.tail[I], s.head[I]])][:, I].max())

    def scale(s, share=1.0):
        """Scale the demand so that the best routing with all roads open loads the busiest road fully; set the overload price to twice the mean trip cost."""
        k = s.m; z = linprog(np.r_[np.zeros(s.C * k), 1], sp.hstack([sp.hstack([sp.eye(k)] * s.C), -sp.csr_matrix(s.cap[:, None])]).tocsr(), np.zeros(k), sp.hstack([sp.block_diag([s.B] * s.C), sp.csr_matrix((s.C * s.n, 1))]).tocsr(), s.b.ravel(),
                             np.c_[np.zeros(s.C * k + 1), np.r_[np.where(s.no, 0, np.inf).ravel(), np.inf]], method="highs-ipm"); assert z.status == 0
        s.b *= share / z.x[-1]; s.Lam = 1e3 * s.cost.sum(); s.memo.clear(); s.Lam = 2 * (s.cost @ s.best(np.arange(k), s.b, s.cap).sum(0)) / s.b.clip(0).sum(); s.memo.clear()


def split(W, I, parts):
    """Cut the roads I into parts of nearly equal size: grow from far apart seeds by hops, then swap nodes' roads to shorten borders by keeping a road with its nearest seed."""
    mid = np.array([W.D[W.tail[a]] + W.D[W.head[a]] for a in I]); seeds = [int(np.argmax(mid[:, W.tail[I[0]]]))]
    d = np.array([[mid[i, W.tail[I[j]]] + mid[i, W.head[I[j]]] for j in range(len(I))] for i in range(len(I))]) if len(I) <= 1000 else None
    while len(seeds) < parts: seeds.append(int(np.argmax(d[seeds].min(0))))
    size = np.full(parts, len(I) // parts); size[:len(I) % parts] += 1; who = np.full(len(I), -1)
    for i in np.argsort(d[seeds].min(0) - np.sort(d[seeds], 0)[min(1, parts - 1)], kind="stable"):  # the clearest cases first
        p = next(p for p in np.argsort(d[seeds][:, i], kind="stable") if size[p] > 0); who[i] = p; size[p] -= 1
    return [I[who == p] for p in range(parts)]


def tree(W, leaf, I=None):
    """Halve again and again; a child is split further itself if its age is more than half of its parent's (so ages at least double)."""
    I = np.arange(W.m) if I is None else I
    if len(I) <= leaf: return (I, [])
    top, todo, kids = W.age(I), split(W, I, 2), []
    while todo:
        J = todo.pop()
        if len(J) > leaf and 2 * W.age(J) > top: todo += split(W, J, 2)
        else: kids.append(J)
    kids = [J for J in kids if len(J) == 1 or 2 * W.age(J) <= top]  # what stays too old is planned road by road by the parent
    return (I, [tree(W, leaf, J) for J in kids])


def areas(W, k): return (np.arange(W.m), [(J, []) for J in split(W, np.arange(W.m), k)])


def shares(W, X, src):
    """Real flow if node v splits by the shares of plan X[src[v]] (fallback: the plan with all roads open, X[-1])."""
    Y = np.zeros((W.C, W.m)); pick = np.asarray(src)[W.tail]
    for c in range(W.C):
        f = np.array([X[p][c, a] for a, p in enumerate(pick)]); s = np.bincount(W.tail, f, W.n); g = X[-1][c]; h = np.bincount(W.tail, g, W.n); w = np.where(s[W.tail] > 1e-7, f / np.maximum(s, 1e-12)[W.tail], np.where(h[W.tail] > 1e-7, g / np.maximum(h, 1e-12)[W.tail], W.near[c]))
        w = np.where(W.tail == W.dests[c], 0, w); P = sp.csr_matrix((w * .999999, (W.head, W.tail)), (W.n, W.n)); y = spsolve((sp.eye(W.n) - P).tocsc(), W.b[c].clip(0)); Y[c] = y[W.tail] * w
    return Y


def newest(W, X, src):
    """Real flow if each vehicle keeps the newest plan of the junctions it has met: X from old to new, node v has X[src[v]]. The plans have no loops, so neither has the flow."""
    U = np.zeros((W.C, W.m)); src = np.asarray(src); at = W.b.clip(0).copy(); tail = W.tail
    for j in np.unique(src):  # at: vehicles that got plan j there, or a newer one
        stop = src > j
        for c, d in enumerate(W.dests):
            y0 = np.where(stop, 0, at[c])
            if y0.sum() < 1e-12: continue
            s = np.bincount(tail, X[j][c], W.n); w = np.where(s[tail] > 1e-7, X[j][c] / np.maximum(s, 1e-12)[tail], W.near[c]); w[stop[tail] | (tail == d)] = 0
            y = spsolve((sp.eye(W.n) - sp.csr_matrix((w * (1 - 1e-9), (W.head, tail)), (W.n, W.n))).tocsc(), y0); U[c] += y[tail] * w; at[c] = np.where(stop, at[c] + y, 0); at[c, d] = 0
    assert np.abs(U @ W.B.T - W.b).max() < 1e-4 * W.b.max(); return U


def nearest(W):
    """For nodes a plan does not use: the way of least cost to the destination."""
    W.near = np.zeros((W.C, W.m))
    for c, d in enumerate(W.dests):
        ok = ~W.no[c]; t = shortest_path(sp.csr_matrix((W.cost[ok], (W.head[ok], W.tail[ok])), (W.n, W.n)), indices=d); r = np.where(ok, W.cost + t[W.head], np.inf)
        for v in range(W.n):
            o = np.flatnonzero(W.tail == v)
            if len(o) and np.isfinite(r[o]).any(): W.near[c, o[np.argmin(r[o])]] = 1


def load(name):
    """Network and demand in TNTP format: NAME_net.tntp and NAME_trips.tntp in the folder TNTP (default: this folder)."""
    here = Path(os.environ.get("TNTP", Path(__file__).parent)); meta, rows = {}, []
    for s in map(str.strip, (here / f"{name}_net.tntp").read_text().splitlines()):
        if s.startswith("<"): key, _, val = s[1:].partition(">"); meta[key.strip()] = val.strip()
        elif s and not s.startswith("~"): rows.append([float(x) for x in s.replace(";", " ").split()[:7]])
    a = np.array(rows); assert len(a) == int(meta["NUMBER OF LINKS"]); zones = int(meta["NUMBER OF ZONES"]); Q = np.zeros((zones, zones))
    for block in (here / f"{name}_trips.tntp").read_text().split("Origin")[1:]:
        o = re.match(r"\s*(\d+)", block)
        for d, v in re.findall(r"(\d+)\s*:\s*([0-9.eE+-]+)", block[o.end():]): Q[int(o[1]) - 1, int(d) - 1] += float(v)
    np.fill_diagonal(Q, 0); return int(meta["NUMBER OF NODES"]), int(meta["FIRST THRU NODE"]) - 1, a[:, 0].astype(np.int64) - 1, a[:, 1].astype(np.int64) - 1, a[:, 2], a[:, 4], Q


def city(name):
    n, ftn, tail, head, cap, time_, Q = load(name); d = [z for z in range(len(Q)) if Q[:, z].sum() > 0]; b = np.zeros((len(d), n))
    for c, z in enumerate(d): b[c, :len(Q)] = Q[:, z]; b[c, z] = 0; b[c, z] = -b[c].sum()
    W = World(n, tail, head, np.maximum(time_, 1e-3), cap, b, d, ftn); W.scale(); return W


def grid(k, seed):
    r = np.random.default_rng(seed); e = [(i * k + j, i * k + j + 1) for i in range(k) for j in range(k - 1)] + [(i * k + j, i * k + j + k) for i in range(k - 1) for j in range(k)]; e += [(b, a) for a, b in e]
    b = np.zeros((2, k * k)); b[0, [0, k, 1]] = 1; b[0, -1] = -3; b[1, [k * k - 2, k * k - 1 - k]] = 1; b[1, 0] = -2; W = World(k * k, *zip(*e), r.uniform(1, 2, len(e)), r.uniform(2, 4, len(e)), b, [k * k - 1, 0]); W.scale(); return W


def informed(W, F, know, R):
    """Best flow if vehicles follow the routes of flow F (next road by its shares) up to the first node in know and are free from there on (Theorem 8)."""
    U = np.zeros((W.C, W.m)); beta = np.zeros((W.C, W.n))
    for c, d in enumerate(W.dests):
        s = np.bincount(W.tail, F[c], W.n); w = np.where(s[W.tail] > 1e-7, F[c] / np.maximum(s, 1e-12)[W.tail], 0); w[know[W.tail] | (W.tail == d)] = 0
        y = spsolve((sp.eye(W.n) - sp.csr_matrix((w * (1 - 1e-9), (W.head, W.tail)), (W.n, W.n))).tocsc(), W.b[c].clip(0)); U[c] = y[W.tail] * w; beta[c] = np.where(know, y, 0); beta[c, d] = 0; beta[c, d] = -beta[c].sum()
    return U + W.best(np.arange(W.m), beta, R - U.sum(0))


def single(W, z, trees):
    """Total planned excess of one closing and one opening of road z (Theorem 6): growing circles and each tree of regions; the centre by its real flow."""
    if not hasattr(W, "near"): nearest(W)
    al = np.arange(W.m); shut = W.cap.copy(); shut[z] = 0; X, Y = W.best(al, W.b, W.cap), W.best(al, W.b, shut); hear = W.hop[:, z]; ends = np.maximum(hear[W.tail], hear[W.head]); out = {}
    def loss(I, F, R, opt): G = F.copy(); G[:, I] = W.best(I, F[:, I] @ W.B[:, I].T, R); return max(W.value(G, R) - opt, 0)
    phase = [(X, shut, W.value(Y, shut)), (Y, W.cap, W.value(X, W.cap))]; none = sum(W.value(F, R) - o for F, R, o in phase); D = int(ends.max()); s = []
    for t in range(D + 1):  # stops when nothing is left to gain: the loss does not grow with the circle
        I = np.flatnonzero((ends <= t) | (al == z)); s.append(sum(loss(I, *p) for p in phase) if len(I) > 1 else none)
        if s[-1] < 1e-6 * phase[0][2]: break
    out["circles"] = sum(s); first = []
    for t in range(D + 1):
        first.append(sum(max(W.value(informed(W, F, hear <= t, R), R) - o, 0) for F, R, o in phase)); assert first[-1] <= (s[t] if t < len(s) else 0) + 1e-4 * phase[0][2], (z, t, first[-1], s)  # proved: never above the circles
        if first[-1] < 1e-6 * phase[0][2]: break
    out["first"] = sum(first)
    for name, T in trees.items():
        ch = []
        while True:
            if len(T[0]) > 1: ch.append(T[0])
            nxt = [k for k in T[1] if z in k[0]]
            if not nxt: break
            T = nxt[0]
        ages = [W.age(I) for I in ch] + [0]; f = [sum(loss(I, *p) for p in phase) for I in ch] + [none]; tot = 0.0  # from the outside in
        for i in range(1, len(f)): tot += (ages[i - 1] - ages[i]) * f[i]
        out[name] = tot
    way = W.hop.mean(1) + W.D.mean(1); c0 = int(np.argmin(np.where(np.arange(W.n) < W.ftn, np.inf, way))); late = W.hop[c0, z] + W.D[c0]; out["centre"] = out["centre_notes"] = 0.0
    for t in range(int(late.max())):
        for F, R, o in phase: out["centre"] += W.value(shares(W, [F, Y if F is X else X, X], (late <= t).astype(int)), R) - o; out["centre_notes"] += max(W.value(informed(W, F, late <= t, R), R) - o, 0)
    return out


def merged_groups(W, E):
    """For each radius the groups of touching circles around the changed roads E: list of (radius, wait, roads). Theorem 7."""
    out, D = [], int(W.hop.max())
    for r in range(1, D + 1):
        G = []
        for e in E:
            S, V = {e}, W.hop[:, e] <= r; U = V[W.tail] & V[W.head]
            for g in [g for g in G if (g[1] & V).any()]: G = [h for h in G if h is not g]; S, V, U = S | g[0], V | g[1], U | g[2]
            G.append((S, V, U))
        for S, V, U in G: near = W.hop[V].min(0) <= r; w = int(W.hop[V][:, near].max()); assert w <= (2 * len(S) + 1) * r; out.append((r, w, np.flatnonzero(U)))
        if len(G) == 1 and G[0][2].all(): break
    return out


def batch(W, E, trees):
    """Total planned excess if the roads E close in one round and open again in one round: merged circles, trees of regions; the centre by its real flow."""
    if not hasattr(W, "near"): nearest(W)
    al = np.arange(W.m); shut = W.cap.copy(); shut[E] = 0; X, Y = W.best(al, W.b, W.cap), W.best(al, W.b, shut); G = merged_groups(W, E); D = W.age(al) + 1; out = dict.fromkeys(["merged", *trees, "centre", "centre_notes"], 0.0)
    way = W.hop.mean(1) + W.D.mean(1); c0 = int(np.argmin(np.where(np.arange(W.n) < W.ftn, np.inf, way))); hear, back = W.hop[c0, E], W.D[c0].astype(int); last = int(hear.max() + back.max())
    for old, new, F, B in ((W.cap, shut, X, Y), (shut, W.cap, Y, X)):
        opt = W.value(B, new); known = [np.where(np.isin(al, np.array(E)[hear <= j]), new, old) for j in range(last + 1)]; plan = [W.best(al, W.b, R) if (R != old).any() else F for R in known]
        for t in range(D + 1):
            H, used = F.copy(), np.zeros(W.m, bool)
            for r, w, U in reversed(G):  # the largest ready groups first
                if w <= t and not used[U].any(): used[U] = True; H[:, U] = W.best(U, F[:, U] @ W.B[:, U].T, new)
            out["merged"] += max(W.value(H, new) - opt, 0)
            for n, T in trees.items():
                def go(T_, beta):
                    I, kids = T_; x = F[:, I] if W.age(I) > t and np.allclose(F[:, I] @ W.B[:, I].T, beta, atol=1e-6) else W.best(I, beta, old if W.age(I) > t else new); H[:, I] = x
                    for J in kids:
                        if len(J[0]) > 1: go(J, x[:, np.searchsorted(I, J[0])] @ W.B[:, J[0]].T)
                H = F.copy(); go(T, W.b); out[n] += max(W.value(H, new) - opt, 0)
        for t in range(last): out["centre"] += W.value(shares(W, [*[plan[j] for j in range(t + 1)], F, X], np.where(back <= t, t - back, t + 1)), new) - opt; out["centre_notes"] += max(W.value(newest(W, [F, *plan[:t + 1]], np.where(back <= t, t - back + 1, 0)), new) - opt, 0)
    return out


def drawn(W, X, k, seed):
    """k roads at random among those in use that can close."""
    return [int(x) for x in np.random.default_rng(seed).choice(np.flatnonzero((W.tail >= W.ftn) & (W.head >= W.ftn) & (X > 1e-6 * X.max())), k, replace=False)]


def check_batch():
    W = grid(5, 3); T, F = tree(W, 8), areas(W, 4); X = W.best(np.arange(W.m), W.b, W.cap).sum(0); busy = np.argsort(-X)
    for z in busy[:3]:  # one closure: trees agree with the exact formula of single(), merged circles lose at most 3 times the growing ones
        a, b = single(W, z, {"nested": T, "fixed": F}), batch(W, [z], {"nested": T, "fixed": F}); assert all(abs(a[n] - b[n]) < 1e-3 * a[n] for n in ("nested", "fixed", "centre")), (a, b); assert a["circles"] - 1e-6 <= b["merged"] <= 3 * a["circles"] + 1e-6
    for k in range(3): E = [int(x) for x in np.random.default_rng(k).choice(busy[:20], 3, replace=False)]; e = batch(W, E, {"nested": T, "fixed": F}); assert e["merged"] <= 7 * min(e["nested"], e["fixed"]); print(E, {n: round(float(v), 1) for n, v in e.items()})
    print("check_batch ok")


def check():
    """Small grids: trees and areas, one common plan gives its own flow, one closure as a set of one."""
    W = grid(4, 1); F = areas(W, 3); nearest(W); al = np.arange(W.m); assert sorted(np.concatenate([J[0] for J in F[1]])) == list(al)
    X = W.best(al, W.b, W.cap); assert np.allclose(X, shares(W, [X, X], np.zeros(W.n, int)), atol=1e-3 * X.max())
    for z in np.argsort(-X.sum(0))[:6]:
        e = single(W, z, {"nested": tree(W, 6), "fixed": F}); assert e["first"] <= e["circles"] + 1e-6 <= min(e["nested"], e["fixed"]) + 2e-6; print("road", z, {k: round(float(v), 2) for k, v in e.items()})
    check_batch()


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "check": check(); sys.exit()
    W = city(a[1]); X = W.best(np.arange(W.m), W.b, W.cap).sum(0); inner = (W.tail >= W.ftn) & (W.head >= W.ftn); trees = {"nested": tree(W, LEAF), "fixed": areas(W, AREAS), "single": (np.arange(W.m), [])}
    if a[0] == "single":
        for z in np.argsort(-X * inner, kind="stable")[int(a[2]):int(a[3])]: print(a[1], z, *(f"{n}={v:.3f}" for n, v in single(W, z, trees).items()), sep="\t", flush=True)
    else:
        for s in a[3:]: print(a[1], a[2], s, *(f"{n}={v:.3f}" for n, v in batch(W, drawn(W, X, int(a[2]), int(s)), trees).items()), sep="\t", flush=True)
