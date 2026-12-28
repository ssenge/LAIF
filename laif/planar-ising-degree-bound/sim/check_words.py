"""Cross-check of Lemma 3, Lemma 6, Proposition 7 and Theorem A of PROOF.md on small planar graphs (floating point, not part of the proof).
Walks are enumerated from the definition."""
import itertools, math, time, numpy as np
import networkx as nx
LAM = 0.22; T0 = time.time()

def nested(m, depth, close=False):
    """Poles 0,1 with m common neighbours; then m common neighbours for each consecutive pair, and so on."""
    G = nx.Graph(); par = {}; new = itertools.count(2); pairs = [(0, 1)]
    for lev in range(depth):
        nxt = []
        for a, b in pairs:
            c = [next(new) for _ in range(m)]
            for x in c: G.add_edge(x, a); G.add_edge(x, b); par[x] = (a, b)
            nxt += list(zip(c, c[1:])) + ([(c[-1], c[0])] if close and lev == 0 and m > 2 else [])
        pairs = nxt
    return G, par
def stacked(levels):
    """Every face of a triangle refilled `levels` times (Apollonian)."""
    G = nx.complete_graph(3); F = [(0, 1, 2)]
    for _ in range(levels):
        N = []
        for a, b, c in F:
            v = len(G); G.add_edges_from([(v, a), (v, b), (v, c)]); N += [(a, b, v), (b, c, v), (a, c, v)]
        F = N
    return G
def double_wheel(n):
    G = nx.cycle_graph(n); G.add_edges_from([(i, p) for i in range(n) for p in (n, n + 1)]); return G
def split(G, big):
    """Peeling of Lemma 3 with threshold `big`; returns parents and F-degrees (threshold 19 is the lemma)."""
    H = G.copy(); par = {}; fd = dict.fromkeys(G, 0)
    while len(H):
        v = next((v for v in H if H.degree(v) < big and sum(H.degree(x) >= big for x in H[v]) <= 2), None)
        if v is None: return None
        par[v] = tuple(x for x in H[v] if H.degree(x) >= big)
        for x in H[v]:
            if x not in par[v]: fd[x] += 1; fd[v] += 1
        H.remove_node(v)
    return par, max(fd.values())

def words(m):
    return [w for w in itertools.product("DU", repeat=2 * m)
            if (h := list(itertools.accumulate(1 if c == "U" else -1 for c in w)))[-1] == 0 and max(h[:-1]) < 0]
def kernel(n, up, down, word, through=None):
    """Number of SAWs in T of the given word, and per start the largest number through one interior vertex."""
    A = np.zeros((n, n)); thr = 0
    for u in range(n):
        cnt = {}; st = [(u,)]
        while st:
            p = st.pop(); i = len(p) - 1
            if i == len(word):
                A[u, p[-1]] += 1
                for z in p[1:-1]: cnt[z] = cnt.get(z, 0) + 1
                continue
            st += [p + (y,) for y in (up if word[i] == "U" else down)[p[-1]] if y not in p]
        thr = max(thr, max(cnt.values(), default=0))
    return A, thr
def test7(name, G, par, mmax):
    assert nx.check_planarity(G)[0]; n = len(G); q = max(d for _, d in G.degree())
    up = [par.get(v, ()) for v in range(n)]; down = [[x for x in range(n) if v in up[x]] for v in range(n)]
    assert max(map(len, up)) <= 2; out = []
    for m in range(1, mmax + 1):
        for w in words(m):
            A, thr = kernel(n, up, down, w); a = (LAM / q) ** m
            assert thr * a <= 2 * m * (4 * LAM) ** m / q + 1e-12, "Lemma 6"
            nm = np.linalg.norm(A, 2) / q ** m
            assert nm <= 2 ** m + 1e-9, "Schur"
            out.append(f"{''.join(w)} {nm:.3f}")
    print(f"{name}: n={n} q={q}  |E_tau|/lam^m (Prop. 7: limsup <= 1):", ", ".join(out), flush=True)

print("== Lemma 3")
for nm, G in [("stacked6", stacked(6)), ("nested(12,2)+F", nested(12, 2)[0]), ("wheel60", double_wheel(60))]:
    par, f = split(G, 19); assert max(map(len, par.values())) <= 2 and f <= 18; print(nm, "n", len(G), "ok, max F-degree", f)
print("== Prop. 7")
for m in (4, 8, 16): test7(f"nested({m},2)", *nested(m, 2), 3 if m < 16 else 2)
for m in (3, 4): test7(f"nested({m},3,closed)", *nested(m, 3, True), 3)
test7("K_{2,40}", *nested(40, 1), 3)
for lv in (4, 5):
    G = stacked(lv); r = next((b, s) for b in range(5, 20) if (s := split(G, b)))
    test7(f"stacked{lv} (threshold {r[0]}, F-degree {r[1][1]})", G, r[1][0], 3)

print("== Theorem A: SAW counts from the definition; growth per step / sqrt(q); claimed limit 3/sqrt2 = 2.121 for q -> inf")
def saws(G, L):
    n = len(G); C = np.zeros((L + 1, n, n)); nb = [list(G[v]) for v in range(n)]
    for u in range(n):
        seen = [False] * n
        def go(v, l):
            C[l, u, v] += 1
            if l == L: return
            seen[v] = True
            for y in nb[v]:
                if not seen[y]: go(y, l + 1)
            seen[v] = False
        go(u, 0)
    return C
for nm, G, L in [("K_{2,20}", nested(20, 1)[0], 5), ("double wheel 24", double_wheel(24), 5), ("stacked3", stacked(3), 6), ("stacked4", stacked(4), 5),
                 ("nested(8,2)", nested(8, 2)[0], 6), ("nested(4,3,closed)", nested(4, 3, True)[0], 6)]:
    q = max(d for _, d in G.degree()); N = [np.linalg.norm(c, 2) for c in saws(G, L)]
    print(f"{nm}: n={len(G)} q={q} |C_l|^(1/l)/sqrt q:", " ".join(f"{N[l] ** (1 / l) / q ** .5:.3f}" for l in range(1, L + 1)),
          " ratios:", " ".join(f"{N[l] / N[l - 1] / q ** .5:.3f}" for l in range(2, L + 1)), flush=True)
print(f"done in {time.time() - T0:.1f} s")
