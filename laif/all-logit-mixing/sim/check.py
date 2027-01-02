"""Checks for PROOFS.md. One core, under 2 minutes.
D0, D1 = a-d, b-c.  State = bitmask.  K = all-logit energy, H = one-logit energy."""
import math, random
import numpy as np, networkx as nx, mpmath as mp
from networkx.generators.atlas import graph_atlas_g

GR = [nx.convert_node_labels_to_integers(G) for G in graph_atlas_g()
      if 2 <= len(G) <= 6 and nx.is_connected(G)]
assert len(GR) == 1 + 2 + 6 + 21 + 112

def energies(G, pay):
    """pay(u,v) -> (D0,D1).  K from its definition, H separately."""
    n = len(G); S = (np.arange(1 << n)[:, None] >> np.arange(n)) & 1
    K = np.zeros((1 << n, 1 << n), int); H = np.zeros(1 << n, int)
    for u, v in G.edges:
        D0, D1 = pay(u, v); k = np.array([[D1 - D0, D1], [D1, 0]])
        K += k[S[:, v][:, None], S[:, u][None]] + k[S[:, u][:, None], S[:, v][None]]
        H += k[S[:, u], S[:, v]]
    assert (np.diag(K) == 2 * H).all() and (K == K.T).all()
    return n, K, H

def minimax(C, src):
    """min over paths of the max edge height, to src (exact integers)"""
    N = len(C); big = 10**9; d = C[src].copy(); d[src] = -big; done = np.zeros(N, bool); done[src] = True
    for _ in range(N - 1):
        u = np.argmin(np.where(done, big, d)); done[u] = True
        d = np.where(done, d, np.minimum(d, np.maximum(d[u], C[u])))
    return d

def barriers(n, K, H):
    N = 1 << n; idx = np.arange(N); C = np.full((N, N), 10**8)
    for i in range(n): C[idx, idx ^ (1 << i)] = np.maximum(H, H[idx ^ (1 << i)])
    h1, ha = minimax(C, N - 1), minimax(K, N - 1)
    return max((h1 - H)[:-1]), max((ha - K.min(1))[:-1]), h1[0], ha[0]

def cutwidth(G):
    G = nx.convert_node_labels_to_integers(G); n = len(G); nb = [sum(1 << v for v in G[u]) for u in G]
    cut = [0] * (1 << n); w = [0] * (1 << n)
    for s in range(1, 1 << n):
        u = s.bit_length() - 1; r = s ^ (1 << u)
        cut[s] = cut[r] + G.degree(u) - 2 * bin(nb[u] & r).count("1")
        w[s] = max(cut[s], min(w[s ^ (1 << i)] for i in range(n) if s >> i & 1))
    return w[-1]
def cover(G): return nx.tensor_product(G, nx.complete_graph(2))

# --- barriers, zero field: Theorems 1, 2 ---
best = 0
for G in GR:
    g1, ga, a, b = barriers(*energies(G, lambda u, v: (1, 1)))
    assert g1 == a == cutwidth(G) and ga == b and g1 <= ga <= 2 * g1
    if nx.is_bipartite(G): assert g1 == ga
    if len(G) <= 5: assert ga == cutwidth(cover(G))
    best = max(best, ga / g1)
assert best == 2
assert barriers(*energies(nx.complete_graph(3), lambda u, v: (1, 1)))[:2] == (2, 2)   # equality, not bipartite
bow = nx.Graph([(0, 1), (1, 2), (0, 2), (0, 3), (3, 4), (0, 4)])
assert barriers(*energies(bow, lambda u, v: (1, 1)))[:2] == (2, 4)
F4 = nx.Graph([e for k in range(4) for e in ((0, 2*k+1), (0, 2*k+2), (2*k+1, 2*k+2))])
assert barriers(*energies(F4, lambda u, v: (1, 1)))[:2] == (4, 8)
for n in range(2, 9):
    g1, ga = barriers(*energies(nx.complete_graph(n), lambda u, v: (1, 1)))[:2]
    assert g1 == n * n // 4 and ga == ((n - 1)**2 + 1) // 2 and ga - g1 == (n - 2)**2 // 4
print("zero field barriers ok")

# --- barriers, risk dominance, also different payoffs on every edge ---
random.seed(1)
def rnd(u, v): D1 = random.randint(1, 9); return random.randint(1, D1), D1
for pay in [lambda u, v: (1, 2), lambda u, v: (2, 3), lambda u, v: (1, 3), lambda u, v: (9, 10)] + [rnd] * 12:
    for G in GR:
        g1, ga = barriers(*energies(G, pay))[:2]
        assert g1 <= ga <= 2 * g1 and (not nx.is_bipartite(G) or g1 == ga)
print("general barriers ok")

# --- finite beta ---
def chains(n, K, H, b):
    """P_one, P_all from the update rule, pi's"""
    N = 1 << n; idx = np.arange(N); S = (idx[:, None] >> np.arange(n)) & 1
    PO = np.zeros((N, N)); PA = np.ones((N, N)); PO[idx, idx] = 1
    for i in range(n):
        j = idx ^ (1 << i); flip = 1 / (1 + np.exp(b * (H[j] - H)))
        PO[idx, j] = flip / n; PO[idx, idx] -= flip / n
        p1 = np.where(S[:, i] == 1, 1 - flip, flip)
        PA *= np.where(S[:, i][None] == 1, p1[:, None], 1 - p1[:, None])
    po = np.exp(-b * H); T = np.exp(-b * K).sum(1)
    assert np.allclose(T[:, None] * PA, np.exp(-b * K))                 # reversibility, weight exp(-bK)
    return PO, PA, po / po.sum(), T / T.sum()
def spec(P, pi): s = np.sqrt(pi); return np.linalg.eigvalsh(s[:, None] * P / s[None])
def tmix(P, pi):
    f = lambda Q: np.abs(Q - pi).sum(1).max() / 2 <= .25
    pw = [P]
    while not f(pw[-1]): pw.append(pw[-1] @ pw[-1])
    if len(pw) == 1: return 1
    t, Q = 2**(len(pw) - 2), pw[-2]
    for k in range(len(pw) - 3, -1, -1):
        R = Q @ pw[k]
        if not f(R): Q = R; t += 2**k
    return t + 1

def check_rel(n, K, H, b, one, allg, allabs, zero, L2=2 * math.log(2)):
    ex = math.exp if isinstance(b, float) else mp.exp
    g1, ga = (int(v) for v in barriers(n, K, H)[:2]); e1, ea = ex(b * g1), ex(b * ga)
    assert e1 / 2**n <= one * (1 + 1e-9) and one <= 2 * n * 4**n * e1
    assert 2 * ea / 4**n <= allg * (1 + 1e-9) and allabs <= 8**n * ea
    assert allabs <= 32**n * one**2 and allabs * n * 16**n >= one
    if zero:
        Z1, Za = sum(ex(-b * int(h)) for h in H), sum(ex(-b * int(k)) for k in K.ravel())
        assert one <= 2 * n * n * Z1 * e1 and allabs <= 2 * (2 * n + 1)**2 * Za * ea
        assert allabs <= 2 * (2 * n + 1)**2 * 16**n * one**2 and allabs * n * n * 8**n >= one
        assert one / n <= allabs * (1 + 1e-7)       # seen on these graphs, not proved in general
for D in [(1, 1), (1, 2)]:
    for G in GR:
        n, K, H = energies(G, lambda u, v: D)
        for b in (0.05, 0.3, 0.8, 1.5, 2.2):
            PO, PA, p1, pa = chains(n, K, H, b); eo, e = spec(PO, p1), spec(PA, pa)
            one, allg, aa = 1 / (1 - eo[-2]), 1 / (1 - e[-2]), 1 / (1 - max(e[-2], -e[0]))
            if max(one, aa) > 1e8: continue                               # double precision limit
            check_rel(n, K, H, b, one, allg, aa, D == (1, 1))
            if nx.is_bipartite(G): assert one / n <= aa * (1 + 1e-7) and aa <= one * (1 + 1e-7)
            if n <= 4:                                                     # Theorem 4, the double cover
                C = nx.convert_node_labels_to_integers(cover(G)); m, KC, HC = energies(C, lambda u, v: D)
                N = 1 << m; idx = np.arange(N); M = np.eye(N)
                for i in range(m):
                    j = idx ^ (1 << i); M[idx, j] = 1 / (2 * m * np.cosh(b * (HC[j] - HC) / 2)); M[idx, idx] -= 1 / (m * (1 + np.exp(b * (HC[j] - HC))))
                tc = 1 / (1 - np.linalg.eigvalsh(M)[-2])
                assert tc / (2 * n) <= aa * (1 + 1e-7) and aa <= tc / 2 * (1 + 1e-7)
                to, ta = tmix(PO, p1), tmix(PA, pa); M1 = math.log(4 * 4**n * math.exp(2 * b * D[1] * G.size()))
                assert ta <= 1 + M1 * 32**n * (1 + to / math.log(2))**2
print("finite beta ok")

# --- 50 digits, large beta ---
mp.mp.dps = 50
def rel_mp(n, K, H, b):
    N = 1 << n; E = {k: mp.exp(-b * k) for k in set(K.ravel().tolist())}
    T = [mp.fsum(E[int(k)] for k in K[i]) for i in range(N)]; A = mp.matrix(N, N); P = mp.eye(N)
    for i in range(N):
        for j in range(N): A[i, j] = E[int(K[i, j])] / mp.sqrt(T[i] * T[j])
        for k in range(n):
            j = i ^ (1 << k); d = b * int(H[j] - H[i]); P[i, j] = 1 / (2 * n * mp.cosh(d / 2)); P[i, i] -= 1 / (n * (1 + mp.exp(d)))
    e = sorted(mp.eigsy(A, eigvals_only=True)); o = sorted(mp.eigsy(P, eigvals_only=True))
    return 1 / (1 - o[-2]), 1 / (1 - e[-2]), 1 / (1 - max(e[-2], -e[0]))
for name, G in [("K3", nx.complete_graph(3)), ("K4", nx.complete_graph(4)), ("bowtie", bow), ("C4", nx.cycle_graph(4))]:
    n, K, H = energies(G, lambda u, v: (1, 1))
    for b in (mp.mpf(5), mp.mpf(10)):
        o, g, a = rel_mp(n, K, H, b); check_rel(n, K, H, b, o, g, a, True)
    print(name, "beta=10: log(t)/beta one, all:", mp.nstr(mp.log(o) / 10, 5), mp.nstr(mp.log(a) / 10, 5))
# with risk dominance t_one/n <= t_all can fail by a constant factor: search the minimum
m = (9,)
for G in GR:
    if G.size() > 8: continue
    n, K, H = energies(G, lambda u, v: (1, 2))
    PO, PA, p1, pa = chains(n, K, H, 2.2); eo, e = spec(PO, p1), spec(PA, pa)
    if eo[-2] < 1 - 1e-8: m = min(m, ((1 - eo[-2]) * n / (1 - max(e[-2], -e[0])), n, sorted(G.edges)))
assert m[0] < .9; print("D=(1,2), beta=2.2: min n t_all/t_one =", m)
print("ALL OK")
