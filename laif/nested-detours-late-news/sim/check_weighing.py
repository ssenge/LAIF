"""Checks for README.md, Theorem 5: exact means for one closing road, and nested regions that weigh old news on small networks (exact enumeration of all states)."""
import itertools
import numpy as np
from scipy.optimize import linprog
r = np.random.default_rng(33)
# 1. one closing road: exact law of (state A rounds ago, state now)
for case in range(300):
    al, be = r.uniform(.002, .3), r.uniform(.02, .6); p = al / (al + be); L = 3.0; e = L * r.uniform(p, 1); rho = 1 - al - be; P = np.array([[1 - al, al], [be, 1 - be]]); st = np.array([1 - p, p])  # state 1: closed
    if e >= .999 * L or e <= 1.001 * L * p: continue
    Astar = np.log((1 - p) / (e / L - p)) / np.log(1 / rho)
    for A in (0, 1, 2, 5, 12, 40):
        J = st[:, None] * np.linalg.matrix_power(P, A); loss = np.array([[0, L - e], [e, 0]])  # loss[detour][closed now]
        follow = J[0] @ loss[0] + J[1] @ loss[1]; none = min(st @ loss[0], st @ loss[1]); weigh = sum(min(J[i] @ loss[0], J[i] @ loss[1]) for i in (0, 1))
        assert abs(follow - L * p * (1 - p) * (1 - rho ** A)) < 1e-12 and abs(none - (L - e) * p) < 1e-12 and abs(weigh - min(follow, none)) < 1e-12; assert abs(A - Astar) < 1e-9 or (follow > none) == (A > Astar)
for ell in (10, 100, 10000): print("mean closure", ell, "rounds, p = 1e-6, e/Lam = 0.5: A*/length =", round(np.log((1 - 1e-6) / (.5 - 1e-6)) / -np.log(1 - 1 / ell - 1e-6 / ell) / ell, 4), "; log 2 =", round(np.log(2), 4))
# 2., 3. small networks, some roads open and close independently; every joint law of old and present states is summed exactly
Lam = 6.0
class Net:
    def __init__(s, n, ro, c, C, dem): s.n, s.ro, s.c, s.C, s.dem, s.m = n, ro, np.array(c, float), np.array(C, float), np.array(dem, float), len(ro); s.B = np.array([[(a == v) * 1. - (b == v) for a, b in ro] for v in range(n)]); s.memo = {}
    def hops(s):
        D = np.full((s.n, s.n), 99); np.fill_diagonal(D, 0)
        for a, b in s.ro: D[a, b] = D[b, a] = 1
        for k in range(s.n): D = np.minimum(D, D[:, [k]] + D[[k], :])
        return D
    def plan(s, I, beta, pi):
        """Least mean cost on the roads I with border plan beta, road a closed with probability pi[a]."""
        key = (tuple(I), tuple(np.round(beta, 7)), tuple(np.round(pi[I], 12)))
        if key not in s.memo:
            k = len(I); x = linprog(np.r_[s.c[I] + Lam * pi[I], Lam * (1 - pi[I])], np.c_[np.eye(k), -np.eye(k)], s.C[I], np.c_[s.B[:, I], np.zeros((s.n, k))], beta, method="highs-ds"); assert x.status == 0; s.memo[key] = x.x[:k]
        return s.memo[key]
def expected(N, T, chg, law, K, twin=False):
    """Exact mean cost of the planned flow. T: nested regions (roads, parts); chg: roads that change; law[a] = (al, be). Each region uses the last state heard by all of its nodes, per road."""
    D = N.hops(); ages = {}
    def collect(t, up):
        I, kids = t; V = sorted({v for a in I for v in N.ro[a]}); A = {a: int(max(D[v, N.ro[a][0]] for v in V)) for a in I if a in chg}; now = {a: min(A.get(a, 99), up.get(a, 99)) for a in chg}; assert all(now[a] >= D[v, N.ro[a][0]] for a in A for v in V), 'news too fresh'; ages[tuple(I)] = {a: min(now.values()) for a in chg} if twin else now; [collect(J, now) for J in kids if J[1]]
    collect(T, {}); lv = {a: sorted({v[a] for v in ages.values()}, reverse=True) for a in chg}; tot = 0.0; paths = []
    for a in chg:  # joint law of the states at all ages in use and now
        al, be = law[a]; P = np.array([[1 - al, al], [be, 1 - be]]); p = al / (al + be); rows = []
        for x in itertools.product((0, 1), repeat=len(lv[a]) + 1):
            q = [1 - p, p][x[0]]; seq = lv[a] + [0]
            for i in range(len(seq) - 1): q *= np.linalg.matrix_power(P, seq[i] - seq[i + 1])[x[i], x[i + 1]]
            rows.append((q, dict(zip(seq[:-1], x[:-1])), x[-1]))
        paths.append(rows)
    for combo in ([(w,) * len(chg) for w in paths[0]] if twin else itertools.product(*paths)):  # twin: both roads always close together, so news of one tells about the other
        q = combo[0][0] if twin else np.prod([w[0] for w in combo])
        if q == 0: continue
        F = np.zeros(N.m)
        def go(t, beta):
            I, kids = t; pi = np.zeros(N.m)
            for a, w in zip(chg, combo): al, be = law[a]; p = al / (al + be); A = ages[tuple(I)][a]; pi[a] = p + (w[1][A] - p) * (1 - al - be) ** A
            x = N.plan(I, beta, pi if K != "trust" else np.array([dict(zip(chg, [w[1][ages[tuple(I)][a]] for a, w in zip(chg, combo)])).get(a, 0.) for a in range(N.m)])); F[I] = x
            for J in kids:
                if J[1]: pos = [I.index(a) for a in J[0]]; go(J, N.B[:, J[0]] @ x[pos])
        go(T, N.dem); R = N.C.copy()
        for a, w in zip(chg, combo): R[a] = 0 if w[2] else N.C[a]
        assert np.allclose(N.B @ F, N.dem, atol=1e-7); tot += q * (N.c @ F + Lam * np.maximum(0, F - R).sum())
    return tot
def fixed(N, chg, law): pi = np.zeros(N.m); pi[chg] = [law[a][0] / sum(law[a]) for a in chg]; x = N.plan(list(range(N.m)), N.dem, pi); return N.c @ x + Lam * (pi * x + (1 - pi) * np.maximum(0, x - N.C)).sum()
leaf = lambda I: (I, [([a], []) for a in I]); gains, bad, w = [], 0, 0
for case in range(60):
    k = int(r.integers(3, 6)); ro = [(2 * i + x, 2 * i + 2 + x) for i in range(k - 1) for x in (0, 1)] + [(2 * i, 2 * i + 1) for i in range(k)] + [(2 * i + 1, 2 * i) for i in range(k)]; m = len(ro); n = 2 * k  # ladder: not series-parallel
    dem = np.zeros(n); dem[0], dem[-1] = 3, -3; dem[1] += 1; dem[-2] -= 1; N = Net(n, ro, r.uniform(.5, 1.5, m), r.choice([1.5, 2, 3, 4], m), dem); I = list(range(m)); col = [min(a, b) // 2 for a, b in ro]
    chg = sorted(int(a) for a in r.choice(2 * (k - 1), 2, replace=False)); law = {a: (r.uniform(.01, .15), r.uniform(.05, .5)) for a in chg}
    cut = int(r.integers(1, k)); lo, hi = [a for a in I if col[a] < cut], [a for a in I if col[a] >= cut]; two = (I, [leaf(lo), leaf(hi)]); parts = [two]
    if cut >= 2: parts.append((I, [(lo, [leaf([a for a in lo if col[a] < 1]), leaf([a for a in lo if col[a] >= 1])]), leaf(hi)]))
    v = [fixed(N, chg, law), expected(N, leaf(I), chg, law, "")] + [expected(N, T, chg, law, "") for T in parts]; t1, t2 = expected(N, leaf(I), chg, law, "trust"), expected(N, two, chg, law, "trust")
    assert all(x >= y - 1e-7 for x, y in zip(v, v[1:])), v; assert v[1] <= t1 + 1e-7; both = {a: law[chg[0]] for a in chg}; u = [fixed(N, chg, both)] + [expected(N, T, chg, both, "", True) for T in [leaf(I)] + parts]; assert all(x >= y - 1e-7 for x, y in zip(u, u[1:])), u
    gains.append(v[1] - v[-1] > 1e-6); bad += t1 > v[0] + 1e-6; w += t2 > t1 + 1e-6
print(f"ladders: fixed >= single plan >= two levels >= three levels in all {len(gains)} cases, also if both roads always close together; regions strictly better than a single plan in {sum(gains)}")
print(f"news taken at face value: single plan worse than a fixed routing in {bad} cases, regions worse than a single plan in {w}")
# a chain of 8 detours, only the first road closes: each further level gains exactly what part 1 says
k = 8; ro = [(i, i + 1) for i in range(k) for _ in (0, 1)]; dem = np.zeros(k + 1); dem[0], dem[-1] = 1, -1; e = .3 * Lam; al, be = .01, .15; p, rho = al / (al + be), 1 - al - be
N = Net(k + 1, ro, [1, 1 + e] * k, [1.] * (2 * k), dem); f = lambda a, b: list(range(2 * a, 2 * b)); trees = [leaf(f(0, 8)), (f(0, 8), [leaf(f(0, 4)), leaf(f(4, 8))]), (f(0, 8), [(f(0, 4), [leaf(f(0, 1)), leaf(f(1, 4))]), leaf(f(4, 8))])]
opt = k + e * p; loss = [expected(N, T, [0], {0: (al, be)}, "") - opt for T in trees]; want = [min(Lam * p * (1 - p) * (1 - rho ** A), (Lam - e) * p) for A in (8, 4, 1)]; assert np.allclose(loss, want) and loss[0] > loss[1] + .01 > loss[2] + .02
print("chain of 8 detours: mean excess with one, two, three levels", np.round(loss, 4))
# limits: a region put between others, and the weighed rule against news at face value on one tree
def gadget(al, be, e1, e2, far):
    ro = [(i, i + 1) for i in range(far)] + [(far, far + 1), (far + 1, far + 2), (far + 1, far + 2)]; g, m, t = far, far + 1, far + 2; alt = [g] + list(range(t + 1, t + 5)) + [t]; ro += list(zip(alt, alt[1:])); dem = np.zeros(t + 5); dem[0], dem[t] = 1, -1
    N = Net(t + 5, ro, [0.] * (far + 2) + [e1] + [e2 / 5] * 5, [1.] * len(ro), dem); z = far + 1; J = leaf([z, z + 1]); M = list(range(far, len(ro))); I = list(range(len(ro))); one = [([a], []) for a in I]
    two, three = (I, [J] + [one[a] for a in I if a not in J[0]]), (I, [(M, [J] + [one[a] for a in M if a not in J[0]])] + one[:far]); L = {z: (al, be)}
    return [expected(N, T, [z], L, w) for T, w in ((two, ""), (three, ""), (two, "trust"))]
Lam = 10.0; a = gadget(.01, .24, 4.3, 4.2, 30); assert a[0] < a[1] - .01; print("a region put in the middle: mean cost", np.round(a[:2], 3))
b = gadget(.007, .2, .43, .33, 30); assert b[0] > b[2] + .01; print("one tree: weighed", round(b[0], 3), "at face value", round(b[2], 3))
