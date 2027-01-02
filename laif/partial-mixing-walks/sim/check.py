"""Asserts for the key inequalities of PROOFS.md (finite instances only)."""
import itertools, math, random
import numpy as np, networkx as nx, scipy.sparse as sp
random.seed(5); np.random.seed(5)

def lazy(G, order=None):
    V = order or list(G); A = nx.to_numpy_array(G, nodelist=V); d = A.sum(1)
    return (np.eye(len(V)) + A / d[:, None]) / 2, d / d.sum(), V

def tmix(P, pi, dl, cap=10**6):
    # s(t) is nonincreasing: doubling, then bisection on stored powers
    ok = lambda Q: (Q / pi).min() >= dl - 1e-13
    if ok(P): return 1
    pw = [P]
    while not ok(pw[-1]):
        pw.append(pw[-1] @ pw[-1]); assert 2**len(pw) < cap
    Q, t = pw[-2], 2**(len(pw) - 2)
    for j in range(len(pw) - 3, -1, -1):
        R = Q @ pw[j]
        if not ok(R): Q, t = R, t + 2**j
    return t + 1

# 1. Theorem 1 and Lemma 1, all sets, small graphs
worst = [0, 0]
for trial in range(40):
    n = random.randint(3, 9)
    while True:
        G = nx.gnp_random_graph(n, random.uniform(.3, .8), seed=random.randrange(10**9))
        if nx.is_connected(G): break
    P, pi, _ = lazy(G); lam = sorted(np.linalg.eigvals(P).real)[-2]
    assert lam >= .25 - 1e-9
    sets = [S for r in range(1, n + 1) for S in itertools.combinations(range(n), r) if pi[list(S)].sum() >= .25 - 1e-12]
    surv = np.ones((len(sets), n)); mask = np.ones((len(sets), n))
    for i, S in enumerate(sets): mask[i, list(S)] = 0
    surv = mask.copy(); hit = [1 - surv.max()]
    while hit[-1] < .9995: surv = mask * (surv @ P.T); hit.append(1 - surv.max())
    for dl in (.001, .01, .1, .3, .5, .75, .9, .99, .999):
        th = max(1, next(i for i, h in enumerate(hit) if h >= dl)); tm = tmix(P, pi, dl)
        assert th <= 18 * tm and tm <= 9600 * dl**-.5 * th
        assert lam**th <= 1 - dl + 1e-9 and lam**tm <= 1 - dl + 1e-9
        worst = [max(worst[0], th / tm), max(worst[1], tm / th)]
    for t in range(1, min(4, len(hit))):
        p = hit[t]; Q = np.linalg.matrix_power(P, 64 * t)
        for u in range(n): assert pi[Q[u] < p / 20 * pi].sum() < .35
        assert (Q @ Q / pi).min() >= .00075 * p * p
print("small graphs: max hit/mix %.2f, max mix/hit %.2f" % tuple(worst))
# constants
assert (.35 - .1) / .9 - 400 / (4 * 63**2) >= .25 and 37**2 * .00075 >= 1
assert 74 * 6000**-.5 + 1 / 6000 <= 1 and 1 - math.exp(-1.5) >= .75 and 8 * .75 / 4 >= math.log(4)

# 2. graphs of Sections 3 and 4
def expander(m, sd):
    while True:
        H = nx.random_regular_graph(3, m, seed=sd)
        if nx.is_connected(H): return H
        sd += 1
def subdiv(G, e, z): G.remove_edge(*e); G.add_edges_from([(e[0], z), (z, e[1])])
def base(M, N, l, clique=False):
    """graph without B; returns G, A vertices, remaining core edges"""
    G = nx.relabel_nodes(expander(N, 1), lambda v: ('c', v)); E = list(G.edges); random.shuffle(E)
    trap = lambda s: nx.relabel_nodes(nx.complete_graph(M) if clique else expander(M, 2), lambda v: (s, v))
    A = trap('a'); G = nx.union(G, A); subdiv(G, E[0], 'zA')
    if clique: G.add_edge('zA', ('a', 0))
    else: subdiv(G, next(iter(A.edges)), ('a', 'x')); G.add_edge('zA', ('a', 'x'))
    rest = E[1:]
    if l:
        subdiv(G, E[1], 'zD'); rest = E[2:]; prev = 'zD'
        for i in range(l):
            p, q, r, s = [(x, i) for x in 'pqrs']
            G.add_edges_from([(prev, p), (p, r), (p, s), (r, s), (r, q), (s, q)]); prev = q
        cap = [('k', i) for i in range(4)]; G.add_edges_from(itertools.combinations(cap, 2))
        subdiv(G, (cap[0], cap[1]), 'w'); G.add_edge(prev, 'w')
    return G, [v for v in G if v[0] == 'a'], rest
def addB(G, e, M, clique=False):
    G = G.copy(); G = nx.union(G, nx.relabel_nodes(nx.complete_graph(M) if clique else expander(M, 3), lambda v: ('b', v)))
    subdiv(G, e, 'zB')
    if clique: G.add_edge('zB', ('b', 0))
    else: subdiv(G, next((x, y) for x, y in G.edges if x[0] == y[0] == 'b'), ('b', 'x')); G.add_edge('zB', ('b', 'x'))
    return G
for clique, M, N, l in ((False, 60, 960, 3), (True, 8, 1024, 0)):
    G0, A, rest = base(M, N, l, clique); V = list(G0); P, pi, _ = lazy(G0, V); S = sp.csr_matrix(P.T)
    ix = {v: i for i, v in enumerate(V)}; mu = np.zeros(len(V)); ia = [ix[v] for v in A]
    deg = np.array([d for _, d in G0.degree(V)]); vA = deg[ia].sum(); mu[ia] = deg[ia] / vA
    vol = vA if clique else len(A)
    ts = [5, 10, 20, 40]; X = np.repeat(mu[:, None], len(rest), 1); h = np.zeros(len(rest)); cols = np.arange(len(rest))
    e1, e2 = [np.array([ix[e[j]] for e in rest]) for j in (0, 1)]; res = {}
    for t in range(1, max(ts) + 1):
        X = S @ X
        for z in (e1, e2): h += X[z, cols]; X[z, cols] = 0
        if t in ts:
            res[t] = h.copy(); bd = 3 * t * t / (2 * vA) / len(rest) if clique else 3 * t * t / (6 * vol) / len(rest)
            assert h.mean() <= bd
            print("clique" if clique else "cubic", "t", t, "mean P(hit e) %.2e bound %.2e" % (h.mean(), bd))
    assert clique or abs(sum(res[t] / res[t].mean() for t in (20, 40)).min()) <= 2
    G = addB(G0, rest[int(np.argmin(res[40]))], M, clique); assert nx.is_connected(G)
    n = len(G); Pf, pf, W = lazy(G)
    if not clique:
        assert all(d == 3 for _, d in G.degree) and n == N + 3 + 2 * (M + 1) + 4 * l + 5
        L = np.linalg.pinv(nx.laplacian_matrix(G, W).toarray().astype(float)); i, j = W.index('w'), W.index('zD')
        assert abs(L[i, i] + L[j, j] - 2 * L[i, j] - (2 * l + 1)) < 1e-6
    for dl in (.001, .003, .01, .03, .1, .3):
        tm = tmix(Pf, pf, dl); lo = (.35 if clique else .5) * math.sqrt(dl) * vol
        # hitting probability of the core from the worst vertex, time to reach dl
        core = np.array([0. if v[0] == 'c' else 1. for v in W]); f = core.copy(); th = 0
        while 1 - f.max() < dl: f = core * (Pf @ f); th += 1
        assert tm > lo
        print("  delta %.3f t_mix %d lower %.1f  hit core %d  ratio %.1f  ratio*sqrt(delta) %.2f" % (dl, tm, lo, th, tm / th, tm / th * dl**.5))
# Theorem 2': cliques K_n, K_4n, K_n joined by two edges, lower bound on t_mix
import numpy as _np
for _n in (4, 8, 12):
    _N = 6*_n; _A = _np.zeros((_N, _N)); _bl = [range(0, _n), range(_n, 5*_n), range(5*_n, 6*_n)]
    for _b in _bl:
        for _u in _b:
            for _v in _b:
                if _u != _v: _A[_u, _v] = 1
    for _u, _v in ((0, _n), (_n+1, 5*_n)): _A[_u, _v] = _A[_v, _u] = 1
    _d = _A.sum(1); _pi = _d/_d.sum(); _P = .5*_np.eye(_N) + .5*_A/_d[:, None]; _Q = _np.eye(_N)
    assert _d.sum() == 18*_n**2 - 6*_n + 4
    for _t in range(1, _n**2//8 + 1):
        _Q = _Q @ _P; assert (_Q/_pi).min() <= .72*_t**2/_n**4 + 1e-12
print("ALL ASSERTS PASSED")
