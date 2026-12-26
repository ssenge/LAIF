"""The rule of carried news (Theorem 14) for several roads that close in one round and open again in one round, against waiting until all nodes know. The same sets of roads as in maps.py batch.
carried.py check | NAME CLOSURES SEED..."""
import sys, numpy as np
import maps, two_rounds
from two_rounds import ride, close


def flows(W, F, E, hear, t, cap):
    """Flow in round t if all roads in E have changed; cap(S) are the capacities if just the changes S happened. World S: as if S were all changes."""
    b0 = W.b.clip(0); m = len(E); cont = {}
    new = np.zeros(W.n, int)  # what node v knows, as bits
    for i in range(m): new |= (hear[:, i] <= t).astype(int) << i
    return parts(W, F, (1 << m) - 1, new, cont, cap, b0)


def parts(W, F, S, new, cont, cap, b0):
    """World S: flow of all vehicles; stores the plan of those that know all of S."""
    al = np.arange(W.m); see = new & S; start = {0: b0}; X = np.zeros((W.C, W.m)); at_S = np.zeros((W.C, W.n))
    while start:
        T = min(start, key=lambda T: (bin(T).count("1"), T)); at = start.pop(T)
        if T == S: at_S = at; continue
        if T and T not in cont: parts(W, F, T, new, cont, cap, b0)
        add = (see & ~T) != 0; u, a = ride(W, np.where(add, 0, at), F if T == 0 else cont[T], add); X += u; a = a + np.where(add, at, 0)
        for v in np.unique(see[add]): k = T | int(v); start[k] = start.get(k, 0) + np.where((see == v) & add, a, 0)
    if S: cont[S] = W.best(al, close(W, at_S), cap(S) - X.sum(0)); X = X + cont[S]
    return X


def loss(W, E):
    al = np.arange(W.m); shut = W.cap.copy(); shut[E] = 0; X, Y = W.best(al, W.b, W.cap), W.best(al, W.b, shut); hear = W.hop[:, E]; out = {"notes": 0.0, "wait": 0.0, "worse": 0}
    for old, new, F, B in ((W.cap, shut, X, Y), (shut, W.cap, Y, X)):
        def cap(S): R = old.copy(); on = [e for i, e in enumerate(E) if S >> i & 1]; R[on] = new[on]; return R
        opt = W.value(B, new); w = W.value(F, new) - opt
        for t in range(int(hear.max()) + 1):
            H = flows(W, F, E, hear, t, cap); assert np.abs(H @ W.B.T - W.b).max() < 1e-4 * W.b.max(); e = W.value(H, new) - opt; assert e > -1e-4 * opt; out["notes"] += max(e, 0); out["wait"] += w; out["worse"] += e > w + 1e-6 * opt
    return out


def check():
    W = maps.grid(4, 1); maps.nearest(W); X = W.best(np.arange(W.m), W.b, W.cap); busy = np.argsort(-X.sum(0))
    for z in busy[:4]: a, b = loss(W, [int(z)])["notes"], maps.single(W, z, {})["first"]; assert abs(a - b) < 1e-3 * max(b, 1), (z, a, b)
    for k in range(4):
        E = [int(x) for x in np.random.default_rng(k).choice(busy[:12], 2, replace=False)]; al = np.arange(W.m); R = {K: W.cap.copy() for K in ((0,), (1,), (0, 1))}
        for K in R: R[K][[E[i] for i in K]] = 0
        F = W.best(al, W.b, W.cap); hear = W.hop[:, E]
        def cap(S): return W.cap if S == 0 else R[tuple(i for i in (0, 1) if S >> i & 1)]
        for t in range(4): a = W.value(flows(W, F, E, hear, t, cap), R[0, 1]); b = W.value(two_rounds.informed2(W, F, [hear[:, 0] <= t, hear[:, 1] <= t], R, R[0, 1], (0, 1))[0], R[0, 1]); assert abs(a - b) < 1e-4 * b, (E, t, a, b)
    print("5 closures", loss(W, [int(x) for x in np.random.default_rng(9).choice(busy[:20], 5, replace=False)])); print("carried ok")


if __name__ == "__main__":
    if sys.argv[1] == "check": check(); sys.exit()
    W = maps.city(sys.argv[1]); maps.nearest(W); X = W.best(np.arange(W.m), W.b, W.cap).sum(0)
    for s in sys.argv[3:]: print(sys.argv[1], sys.argv[2], s, *(f"{k}={v:.3f}" for k, v in loss(W, maps.drawn(W, X, int(sys.argv[2]), int(s))).items()), sep="\t", flush=True)
