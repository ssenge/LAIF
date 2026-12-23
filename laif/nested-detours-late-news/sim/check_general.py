"""Checks for README.md, Theorem 3: nested regions on the bridge and on random networks with several destinations, by linear programs."""
import numpy as np
from scipy.optimize import linprog
r = np.random.default_rng(12); Lam = 3.0
class Net:
    def __init__(s, n, ro, c, dem):  # dem[d][v]: demand from v to destination dests[d]
        s.n, s.ro, s.c, s.dem = n, ro, c, dem; s.C, s.m = len(dem), len(ro); s.D = np.full((n, n), 10 ** 6)
        for v in range(n):
            s.D[v, v] = 0; todo = [v]
            for x in todo:
                for a, b in ro:
                    for p, q in ((a, b), (b, a)):
                        if p == x and s.D[v, q] == 10 ** 6: s.D[v, q] = s.D[v, x] + 1; todo.append(q)
        s.B = np.array([[(a == v) * 1. - (b == v) for a, b in ro] for v in range(n)])
    def best(s, I, beta, R):
        """Best flow on the roads I with border plan beta[d][v], capacities R; returns value and flow per destination."""
        k = len(I); C = s.C; o = np.r_[np.tile(s.c[I], C), np.full(k, Lam)]; Au = np.c_[np.tile(np.eye(k), C), -np.eye(k)]
        Ae = np.zeros((C * s.n, C * k + k))
        for d in range(C): Ae[d * s.n:(d + 1) * s.n, d * k:(d + 1) * k] = s.B[:, I]
        x = linprog(o, Au, R[I], Ae, np.concatenate(beta), method="highs-ds"); assert x.status == 0, x.message
        return x.fun, x.x[:C * k].reshape(C, k)
    def nodes(s, I): return sorted({v for a in I for v in s.ro[a]})
    def age(s, I): return int(max(s.D[v, s.ro[a][0]] for v in s.nodes(I) for a in I))
def tree(N, I, size):  # random nested regions: split the roads by distance from two random nodes
    if len(I) <= size: return (I, [([a], []) for a in I])
    u, v = r.choice(N.nodes(I), 2, replace=False); left = [a for a in I if N.D[u, N.ro[a][0]] <= N.D[v, N.ro[a][0]]]; right = [a for a in I if a not in left]
    return (I, [tree(N, left, size), tree(N, right, size)]) if left and right else (I, [([a], []) for a in I])
def regions(t): return [t] + [x for J in t[1] for x in regions(J)] if t[1] else []
def run(N, T, Rs, exact, each=None):
    tot, lim = 0.0, 0.0; ag = {tuple(t[0]): N.age(t[0]) for t in regions(T)}
    root = [np.array(d, float) for d in N.dem]
    for k in range(len(Rs)):
        F = np.zeros((N.C, N.m)); R = Rs[k]; brackets = 0.0
        def plan(t, beta):
            nonlocal brackets
            I, kids = t; A = ag[tuple(I)]; old = Rs[max(k - A, 0)]; seen = np.full(N.m, np.nan); seen[I] = old[I]  # only roads of I are read
            x = N.best(I, beta, seen)[1]; fI, xo = N.best(I, beta, R); bound = Lam * np.abs(R[I] - old[I]).sum(); s, f = -fI, 0.0
            for J in kids:
                pos = [I.index(a) for a in J[0]]; b, bo = ([N.B[:, J[0]] @ y[d, pos] for d in range(N.C)] for y in (x, xo))
                if len(J[0]) == 1:  # a road: its flow is its plan
                    a = J[0][0]; val = lambda y, q: N.c[a] * y[:, pos[0]].sum() + Lam * max(0, y[:, pos[0]].sum() - q[a]); F[:, a] = x[:, pos[0]]
                    v = [val(x, R), val(x, old), val(xo, R), val(xo, old)]
                else:
                    v = [N.best(J[0], b, R)[0], N.best(J[0], b, old)[0], N.best(J[0], bo, R)[0], N.best(J[0], bo, old)[0]] if exact else [N.best(J[0], b, R)[0], 0, 0, 0]
                s += v[0]; f += v[0] - v[1] - v[2] + v[3]
            assert -1e-6 < s <= bound + 1e-6, (s, bound); brackets += s
            if exact: assert s <= f + 1e-6, (s, f)
            for J in kids:
                if len(J[0]) > 1: pos = [I.index(a) for a in J[0]]; plan(J, [N.B[:, J[0]] @ x[d, pos] for d in range(N.C)])
        plan(T, root); assert np.allclose(N.B @ F.T, np.array(root).T, atol=1e-7)  # the plans fit together to one flow
        y = F.sum(0); ex = N.c @ y + Lam * np.maximum(0, y - R).sum() - N.best(list(range(N.m)), root, R)[0]; assert abs(ex - brackets) < 1e-6 and ex > -1e-6; tot += ex
        if each is not None: each.append(ex)
    Var = lambda I: Lam * np.abs(np.diff(Rs[:, I], axis=0)).sum(); lim = sum(ag[tuple(t[0])] * Var(t[0]) for t in regions(T)); assert tot <= lim + 1e-6
    return tot, lim, max(ag.values()) * Var(list(range(N.m)))
def changes(m, K, p, top): 
    Rs = np.empty((K, m)); Rs[0] = r.uniform(0, top, m)
    for k in range(1, K): Rs[k] = np.where(r.random(m) < p, r.uniform(0, top, m), Rs[k - 1])
    return Rs
# bridge s=0, a=1, b=2, t=3, once with one and once with two destinations; every tree of two regions
ro = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]
for dem in ([[6, 0, 0, -6]], [[4, 0, 0, -4], [3, 0, -3, 0]]):
    N = Net(4, ro, np.array([1., 2, .5, 2, 1]), dem); w = 0.0
    for left in ([0], [0, 1], [2, 3, 4], [0, 2, 3], [1, 2, 4], [0, 1, 2]):
        right = [a for a in range(5) if a not in left]; leaf = lambda I: (I, [([a], []) for a in I] if len(I) > 1 else []); t, l, _ = run(N, (list(range(5)), [leaf(left), leaf(right)]), changes(5, 25, .1, 6), True); w = max(w, t / l if l else 0)
    print("bridge,", len(dem), "destination(s): largest total excess / bound", round(w, 3))
w = 0.0
for case in range(8):
    n = int(r.integers(6, 10)); ro = [(v, v + 1) for v in range(n - 1)] + [(v + 1, v) for v in range(n - 1)]
    while len(ro) < 3 * n: a, b = (int(x) for x in r.choice(n, 2, replace=False)); ro += [(a, b)] if (a, b) not in ro and abs(a - b) <= 3 else []
    dem = [];
    for d in r.choice(n, 2, replace=False): q = r.uniform(0, 3, n) * (r.random(n) < .5); q[d] = 0; q[d] = -q.sum(); dem.append(list(q))
    N = Net(n, ro, r.uniform(1, 3, len(ro)), dem); T = tree(N, list(range(len(ro))), 6); t, l, c = run(N, T, changes(len(ro), 14, .05, 4), case < 4); w = max(w, t / l if l else 0)
print("random networks, two destinations, up to", max(len(x[0]) for x in regions(T)), "roads: largest total excess / bound", round(w, 3))
# parts 1 and 2: a ladder whose ages at least halve from level to level, against a single plan; a short detour inside a region
L = 9; ro = [(2 * i + x, 2 * i + 2 + x) for i in range(L) for x in (0, 1)] + [(2 * i, 2 * i + 1) for i in range(L + 1)] + [(2 * i + 1, 2 * i) for i in range(L + 1)]
q = [0.0] * (2 * L + 2); q[0], q[-1], q[1], q[-2] = 4, -4, 2, -2; N = Net(2 * L + 2, ro, r.uniform(1, 2, len(ro)), [q]); col = [min(a, b) // 2 for a, b in ro]
def halves(lo, hi, stop):
    I = [a for a in range(len(ro)) if lo <= col[a] < hi]; mid = (lo + hi) // 2
    return (I, [([a], []) for a in I]) if hi - lo <= stop else (I, [halves(lo, mid, stop), halves(mid, hi, stop)])
T = halves(0, L + 1, 3); flat = (T[0], [([a], []) for a in T[0]]); ages = [(N.age(t[0]), [N.age(J[0]) for J in t[1] if len(J[0]) > 1]) for t in regions(T)]
if all(a >= 2 * b for a, bs in ages for b in bs): tag = "ages at least halve"
else: T = (T[0], [halves(0, 3, 9), halves(3, 6, 9), halves(6, L + 1, 9)]); ages = [(N.age(t[0]), [N.age(J[0]) for J in t[1] if len(J[0]) > 1]) for t in regions(T)]; tag = "three parts"
assert all(a >= 2 * b for a, bs in ages for b in bs), ages
for x in range(3):
    Rs = changes(len(ro), 40, .02, 5); (n1, lim, one), (n2, _, _) = run(N, T, Rs, False), run(N, flat, Rs, False); assert n1 <= lim + 1e-6 <= 2 * one + 2e-6; print(f"ladder ({tag}, ages {ages[0]}): regions {n1:.1f}, single plan {n2:.1f}, bound {lim:.1f}, twice the bound of a single plan {2 * one:.1f}")
J = Net(3, [(0, 1), (0, 2), (2, 1)], np.array([1., .5, .6]), [[0, 0, 0]]); d = [J.best([0, 1, 2], [np.array([y, -y, 0.])], np.array([50., 60, 60]))[0] - J.best([0, 1, 2], [np.array([y, -y, 0.])], np.array([0., 60, 60]))[0] for y in np.linspace(0, 50, 11)]
assert np.ptp(d) <= .1 * 50 + 1e-6 < Lam * 50; print(f"change absorbed by an inner detour: oscillation {np.ptp(d):.1f} against {Lam * 50:.0f}")
for reps in (3, 6, 12):  # z changes with a period equal to the age of the single plan: this plan is always right, the regions are not
    ro = [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5), (5, 4), (0, 6), (6, 7), (7, 8), (8, 4)]; M = Net(9, ro, np.array([1., 1, 1, 1, 1.75, 1.75, 1.35, 1.35, 1.35, 1.35]), [[2, 0, 0, 0, -2, 0, 0, 0, 0]]); all_ = list(range(10)); inn = [2, 3, 4, 5]; T = (all_, [([a], []) for a in all_ if a not in inn] + [(inn, [([a], []) for a in inn])])
    per = M.age(all_); Rs = np.tile([2., 2, 2, 2, 1, 1, 1, 1, 1, 1], (per * reps, 1)); Rs[:, 3] = [2. * (k % per < per // 2) for k in range(per * reps)]; a, b = run(M, T, Rs, False)[0], run(M, (all_, [([a], []) for a in all_]), Rs, False)[0]
    assert a > b + 1; print(f"changes in step with the largest age, {reps} periods: regions {a:.1f}, single plan {b:.1f}")
# part 3: nested detours; exact mean over three coins, least possible value for comparison
import itertools
for d, e, b in (([1, 3], [1.5, 1.0], [2, 1]), ([2, 3], [1.2, 2.0], [1, 2]), ([1, 2, 3], [1.5] * 3, [1, 1, 1])):
    D = d[-1]; W = float(sum(b)); main = list(range(D + 1)); t = D + 1; ro = [(v, v + 1) for v in main]; c = [1.0] * (D + 1); cap = [W] * (D + 1); z = D; new = t + 1; reg = []
    for di, ei, bi in zip(d, e, b):
        way = [D - di] + list(range(new, new + di)) + [t]; new += di; B = list(range(len(ro), len(ro) + di + 1)); ro += list(zip(way, way[1:])); c += [1 + ei / (di + 1)] * (di + 1); cap += [float(bi)] * (di + 1); reg.append((di, B))
    q = [0.0] * new; q[0], q[t] = W, -W; N = Net(new, ro, np.array(c), [q]); T = None
    for i, (di, B) in enumerate(reg):
        own = list(range(D - di, D + 1 if i == 0 else D - reg[i - 1][0])) + B; T = (sorted(own + (T[0] if T else [])), [([a], []) for a in own] + ([T] if T else []))
    assert [N.age(x[0]) for x in regions(T)][::-1] <= [x + 1 for x in d] and max(N.age(x[0]) - y - 1 for x, y in zip(regions(T)[::-1], d)) <= 0
    mean = 0.0
    for coins in itertools.product((0, 1), repeat=3):
        Rs = np.tile(cap, (3 * D, 1)); Rs[:, z] = W * np.repeat(coins, D); each = []; run(N, T, Rs, False, each); mean += sum(each[2 * D:]) / 8
    up, low = Lam / 4 * sum((x + 1) * y for x, y in zip(d, b)), sum(x * y * min(f, Lam - f) for x, y, f in zip(d, b, e)) / 2; assert mean <= up + 1e-6 and mean <= 4 * low + 1e-6; print(f"nested detours d {d}: mean excess {mean:.2f}, bound {up:.2f}, no rule below {low:.2f}")
