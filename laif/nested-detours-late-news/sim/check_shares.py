"""Checks for README.md, Theorem 10: the rule of shares carried out vehicle by vehicle under changes in any rounds, and the network of parts 1 and 3."""
import numpy as np
from scipy.optimize import linprog
from check_circles import Net
from check_any_change import best_for, build, cut, split
def reroute(N, x, know, R):
    """First informed node in state R: new routes per old route, as (part driven, node, new flow by roads, amount); and the whole flow."""
    K = len(N.b); u = np.zeros((K, N.m)); b = np.zeros((K, N.n)); at = []
    for k, p, y in x:
        pre, v = cut(N, p, know); u[k, list(pre)] += y; at.append((pre, v))
        if v is not None: b[k, v] += y; b[k, int(np.argmin(N.b[k]))] -= y
    A = np.hstack([np.tile(np.eye(N.m), K), -np.eye(N.m)]); E = np.hstack([np.kron(np.eye(K), N.B), np.zeros((K * N.n, N.m))])
    s = linprog(np.r_[np.tile(N.c, K), np.full(N.m, N.Lam)], A, R - u.sum(0), E, b.ravel()); assert s.status == 0; free = s.x[:K * N.m].reshape(K, N.m); return u + free, free, at
def onward(N, k, v, free, y):
    """y vehicles for destination row k go on from v by the proportions of the new flow."""
    F = np.zeros(N.m); d = int(np.argmin(N.b[k])); here = {v: y}
    for _ in range(4 * N.n):
        nxt = {}
        for w, a in here.items():
            if w == d or a < 1e-12: continue
            out = [i for i, r in enumerate(N.ro) if r[0] == w]; f = free[k, out]
            for i, g in zip(out, f / f.sum()):
                if g > 0: F[i] += a * g; nxt[N.ro[i][1]] = nxt.get(N.ro[i][1], 0) + a * g
        here = nxt
    return F
def shares():
    r = np.random.default_rng(4); rounds = busy = 0; ratio = []
    for case in range(8):
        n = 7; e = {(i, (i + 1) % n) for i in range(n)} | {((i + 1) % n, i) for i in range(n)}
        while len(e) < 2 * n + 4: a, b = map(int, r.integers(0, n, 2)); e |= {(a, b)} if a != b else set()
        ro = sorted(e); dem = np.zeros((2, n)); p = r.permutation(n); dem[0, p[0]], dem[0, p[1]] = 2, -2; dem[1, p[2]], dem[1, p[3]] = 1.5, -1.5
        N = Net(n, ro, r.uniform(1, 2, len(ro)), r.uniform(1, 2.5, len(ro)), dem, 9.); al = list(range(N.m)); D = int(N.D.max()) + 1; m = 2 + case % 2; when, k = [], D
        while len(when) < 10: k += int(r.integers(0, D)); when += [k] if len(when) < m or k - when[-m] >= D else []  # at most m in D rounds in a row
        R = N.C.copy(); events = []
        for k in when: z = int(r.integers(N.m)) if r.random() < .3 or not events else int(r.choice(np.flatnonzero(N.best(al, N.b, None).sum(0) > 1e-6))); new = R.copy(); new[z] = r.choice([0, r.uniform(0, 1) * N.C[z], N.C[z]]); events.append((k, z, new[z], abs(new[z] - R[z]))); R = new
        loss = 0
        for k in range(when[-1] + D + 1):
            S, late = N.C.copy(), []
            for h, z, v, d in events:
                if h <= k - D: S[z] = v
                elif h <= k: late.append((h, z, v, d))
            now = S.copy(); F = best_for(N, S); x = split(N, F); G, err, plan = [], [], []
            for h, z, v, d in late:
                now[z] = v; Q = S.copy(); Q[z] = v; g, free, at = reroute(N, x, {w for w in range(n) if N.D[w, ro[z][0]] <= k - h}, Q); G.append(g); plan.append((free, at)); err.append(N.val(g, al, Q) - N.val(best_for(N, Q), al, Q)); assert -1e-6 < err[-1] < 9 * sum(f for l, y, _, f in late if y == z and l <= h) + 1e-6
            low = N.val(best_for(N, now), al, now); X = sum(G) / m + (1 - len(late) / m) * F; real = np.zeros(N.m)
            for j, (c, route, y) in enumerate(x):  # vehicles of one route: along it every informed change takes y / m of those not changed yet
                left = y; stops = {}
                for free, at in plan:
                    pre, v = at[j]
                    if v is not None: stops.setdefault(len(pre), []).append((v, free))
                for h in range(len(route) + 1):
                    for v, free in stops.get(h, []): assert left >= y / m - 1e-9; left -= y / m; real += onward(N, c, v, free, y / m)
                    if h < len(route): real[route[h]] += left
            over = N.c @ real + 9 * np.maximum(0, real - now).sum() - low; assert over <= N.val(X, al, now) - low + 1e-5  # the same flow, apart from which vehicles take which new way
            tot = 9 * sum(d for *_, d in late); assert over <= sum(err) / m + (1 - 1 / m) * tot + 1e-5; loss += over; rounds += 1; busy += len(late) > 1
        ratio.append(loss / (D * 9 * sum(d for *_, d in events)))
    print(f"rule of shares on 8 random networks, 10 changes each in random rounds: bound holds in {rounds} rounds, {busy} of them with several late changes; loss at most {max(ratio):.2f} of D Var")
def everybody():
    for m, L, K, Lam in ((2, 3, 3, 1.), (2, 5, 2, 4.), (4, 6, 2, 2.)):
        W = [("s", "s'", L, 1, L), ("s'", "b", K, m, 1)]
        for i in range(m): W += [(f"u{i}", f"w{i}", 1, 1, 1), (f"w{i}", "b", K, m, L + 1), (f"u{i}", "s", K, m, 1)]
        ix, ro, c, C, at = build(W); dem = np.zeros((m, len(ix)))
        for i in range(m): dem[i, ix[f"u{i}"]] = 1; dem[i, ix["b"]] = -1
        N = Net(len(ix), ro, c, C, dem, Lam); al = list(range(N.m)); Z = [at[f"u{i}", f"w{i}"][0] for i in range(m)]; D = N.D
        assert all(D[ix[f"u{i}"], ix[f"u{j}"]] == 2 * K and D[ix[f"u{i}"], ix[v]] >= K for i in range(m) for j in range(m) if i != j for v in ("s", "s'", "b"))
        def cost(shut, x):
            F = np.zeros((1, N.m)); R = N.C.copy(); R[[Z[i] for i in shut]] = 0
            for i, y in enumerate(x): F[0, at[f"u{i}", "s"] + at["s", "s'"] + at["s'", "b"]] += y; F[0, at[f"u{i}", f"w{i}"] + at[f"w{i}", "b"]] += 1 - y
            return N.val(F, al, R) - N.val(best_for(N, R), al, R)
        every = range(m); assert abs(cost(every, [0] * m) - Lam) < 1e-6 and abs(cost([0], [1] + [0] * (m - 1))) < 1e-6 and abs(cost(every, [1] * m) - (m - 1) * (L - 1) * Lam) < 1e-6; r = np.random.default_rng(0)
        for _ in range(30): x = r.random(m); assert abs(cost(every, x) - Lam * (1 - x.sum() + L * max(0, x.sum() - 1))) < 1e-6 and cost([0], x) >= Lam * (1 - x[0]) - 1e-6
        print(f"m = {m}, L = {L}: all closed, everybody for himself {cost(every, [1] * m):.0f}, ignoring {cost(every, [0] * m):.0f}, shares of 1/m {cost(every, [1 / m] * m):.0f} per round")
if __name__ == "__main__": everybody(); shares()
