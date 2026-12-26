"""Two roads that close in different rounds and stay closed: the rule of carried news (first, Theorem 14) against one centre (centre, centre_notes as in maps.py), shares of 1/2 (Theorem 10) and ignoring late news.
two_rounds.py NAME FROM TO: pairs of roads from the busiest quarter, the second closure 0 to (largest number of hops) rounds after the first."""
import sys, numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import spsolve
import maps


def ride(W, start, F, stop):
    """Vehicles start at nodes (commodity x node), follow the shares of F and stop at the first node in stop: flow, arrivals."""
    U = np.zeros((W.C, W.m)); arr = np.zeros((W.C, W.n))
    for c, d in enumerate(W.dests):
        s = np.bincount(W.tail, F[c], W.n); w = np.where(s[W.tail] > 1e-7, F[c] / np.maximum(s, 1e-12)[W.tail], 0); w[stop[W.tail] | (W.tail == d)] = 0
        y = spsolve((sp.eye(W.n) - sp.csr_matrix((w * (1 - 1e-9), (W.head, W.tail)), (W.n, W.n))).tocsc(), start[c]); U[c] = y[W.tail] * w; arr[c] = np.where(stop, y, 0); arr[c, d] = 0
    return U, arr


def close(W, arr): b = arr.copy(); b[np.arange(W.C), W.dests] = -arr.sum(1); return b


def informed2(W, F, know, R, Rt, true, G=None):
    """Vehicles with notes: along F to the first node that knows a change, then the best way for what the vehicle knows; know[i] = nodes that know change i."""
    al = np.arange(W.m); b0 = W.b.clip(0); cont, G = {}, {}
    for i in true:
        u, a = ride(W, b0, F, know[i]); cont[i] = W.best(al, close(W, a), R[(i,)] - u.sum(0)); G[i] = u + cont[i]
    if len(true) == 1: return G[0], G
    u, a = ride(W, b0, F, know[0] | know[1]); both = know[0] & know[1]; free = np.where(both, a, 0)
    for i in (0, 1): v, a2 = ride(W, np.where(know[i] & ~both, a, 0), cont[i], know[1 - i]); u = u + v; free = free + a2
    return u + W.best(al, close(W, free), Rt - u.sum(0)), G


def losses(W, z, s):
    al = np.arange(W.m); b0 = W.b.clip(0); F = W.best(al, W.b, W.cap); R = {}; 
    for K in ((), (0,), (1,), (0, 1)): R[K] = W.cap.copy(); R[K][[z[i] for i in K]] = 0
    Y = {K: W.best(al, W.b, R[K]) for K in R}; opt = {K: W.value(Y[K], R[K]) for K in R}
    way = W.hop.mean(1) + W.D.mean(1); c0 = int(np.argmin(np.where(np.arange(W.n) < W.ftn, np.inf, way))); late = [W.hop[c0, a] + W.D[c0] for a in z]; out = dict.fromkeys(("first", "shares", "ignore", "centre", "centre_notes", "full"), 0.); steps = int(max(s + W.hop.max(), s + max(x.max() for x in late))) + 1; hurt = 0
    for t in range(steps):
        true = (0, 1) if t >= s else (0,); know = [W.hop[:, z[i]] <= t - s * i for i in (0, 1)]; Rt, o = R[true], opt[true]
        X, G = informed2(W, F, know, R, Rt, true)
        old = t > W.hop.max(); base = Y[(0,)] if old else F  # the first closure is known to all junctions
        if old and t >= s: u, a = ride(W, b0, base, know[1]); late2 = u + W.best(al, close(W, a), Rt - u.sum(0)); sh = late2 / 2 + base / 2
        else: sh = base if old else G[0] / 2 + (G[1] / 2 if t >= s else F / 2)
        e = {"first": X, "shares": sh, "ignore": base}
        for n, x in e.items(): assert W.value(x, Rt) > o - 1e-5 * o and np.abs(x @ W.B.T - W.b).max() < 1e-4 * W.b.max(), (n, np.abs(x @ W.B.T - W.b).max()); out[n] += max(W.value(x, Rt) - o, 0)
        hurt += W.value(X, Rt) > W.value(base, Rt) + 1e-6 * o
        C, _ = informed2(W, F, [late[i] <= t - s * i for i in (0, 1)], R, Rt, true); assert np.abs(C @ W.B.T - W.b).max() < 1e-4 * W.b.max(); out["centre_notes"] += max(W.value(C, Rt) - o, 0)  # the centre's plans, given to vehicles the same way: no loops
        k0, k1 = late[0] <= t, late[1] <= t - s; out["centre"] += max(W.value(maps.shares(W, [F, Y[(0,)], Y[(1,)], Y[(0, 1)], F], k0 + 2 * k1), Rt) - o, 0)
    out["worse_rounds"] = hurt; out["rounds"] = steps; out.pop("full"); return out


def pairs(W, seed, n):
    """The test on maps: pairs from the busiest quarter of the real roads, the second closure 0 to max hops rounds later."""
    X = W.best(np.arange(W.m), W.b, W.cap).sum(0); real = np.flatnonzero((W.tail >= W.ftn) & (W.head >= W.ftn)); busy = real[np.argsort(-X[real], kind="stable")[:len(real) // 4]]; r = np.random.default_rng(seed)
    return [(r.choice(busy, 2, replace=False), int(r.integers(0, W.hop.max() + 1))) for _ in range(n)]


if __name__ == "__main__":
    W = maps.city(sys.argv[1]); maps.nearest(W); a, b = map(int, sys.argv[2:])
    for j, (z, s) in list(enumerate(pairs(W, 0, b)))[a:]: print(sys.argv[1], j, *z, s, *(f"{k}={v:.3f}" for k, v in losses(W, z, s).items()), sep="\t", flush=True)
