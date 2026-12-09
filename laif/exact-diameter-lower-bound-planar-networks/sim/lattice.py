"""Triangular-lattice gadget: exact unweighted planar diameter encodes disjointness on Theta(s^2) elements
with a 3-edge cut and hop diameter O(s). Checks planarity, the cut, the distance formula and the dichotomy."""
import itertools, random, sys
import networkx as nx

def tri(s, tag):
    G = nx.Graph()
    pts = [(i, j) for i in range(s + 1) for j in range(s + 1 - i)]
    for (i, j) in pts:
        for di, dj in [(1, 0), (0, 1), (1, -1)]:
            q = (i + di, j + dj)
            if q[0] >= 0 and q[1] >= 0 and q[0] + q[1] <= s:
                G.add_edge((tag, i, j), (tag,) + q)
    return G, pts

def bary(s, p):
    return (p[0], p[1], s - p[0] - p[1])

def build(s, L, S, T, elems):
    G = nx.Graph()
    A, _ = tri(s, 'A'); B, _ = tri(s, 'B')
    G.add_edges_from(A.edges); G.add_edges_from(B.edges)
    corners = [(s, 0), (0, s), (0, 0)]          # corner k has y_k = s
    for k, c in enumerate(corners):             # cut path c_k ... d_k of length L
        path = [('A',) + c] + [('P', k, t) for t in range(1, L)] + [('B',) + c]
        nx.add_path(G, path)
    h = 2 * s // 3
    for idx, y in enumerate(elems):
        a = ('A', y[0], y[1])
        z = tuple(h - v for v in y)
        b = ('B', z[0], z[1])
        # two extra vertices either way, so n does not depend on S, T: a path of length 2, or two leaves
        for v, tag, inset in ((a, 'a', idx in S), (b, 'b', idx in T)):
            if inset:
                nx.add_path(G, [v, (tag, idx, 0), (tag, idx, 1)])
            else:
                G.add_edges_from([(v, (tag, idx, 0)), (v, (tag, idx, 1))])
    return G

def elements(s):
    h = 2 * s // 3
    return [p for p in ((i, j) for i in range(s + 1) for j in range(s + 1 - i)) if max(bary(s, p)) <= h]

def diam(G):
    return max(max(nx.single_source_shortest_path_length(G, v).values()) for v in G)

def check(s, trials, rng, L):
    assert s % 3 == 0
    E = elements(s); N = len(E)
    theta = L + 4 * s // 3 + 4
    # distance formula inside a triangle
    A, pts = tri(s, 'A')
    for k, c in enumerate([(s, 0), (0, s), (0, 0)]):
        d = nx.single_source_shortest_path_length(A, ('A',) + c)
        for p in pts:
            assert d[('A',) + p] == s - bary(s, p)[k]
    # Lemma 2 for every cross pair
    G0 = build(s, L, set(), set(), E)
    for p in pts:
        d = nx.single_source_shortest_path_length(G0, ('A',) + p)
        for q in pts:
            assert d[('B',) + q] == L + min(2 * s - bary(s, p)[k] - bary(s, q)[k] for k in range(3))
    cases = [(set(), set())] + [(set(rng.sample(range(N), rng.randint(0, N))), set(rng.sample(range(N), rng.randint(0, N)))) for _ in range(trials)]
    for S, T in cases:
        if rng.random() < 0.5 and N:          # force a single common element sometimes
            x = rng.randrange(N); T = (T - S) | {x}; S = S | {x}
        G = build(s, L, S, T, E)
        dm = diam(G)
        if S & T:
            assert dm == theta, (s, dm, theta)
        else:
            assert dm <= theta - 1, (s, dm, theta)
    G = build(s, L, set(range(N)), set(), E)
    assert G.number_of_nodes() == build(s, L, set(), set(range(N)), E).number_of_nodes()
    assert nx.check_planarity(G)[0]
    side = lambda v: v[0] in ('A', 'a') or (v[0] == 'P' and v[2] <= L // 2)  # any one edge per joining path works
    cut = [e for e in G.edges if side(e[0]) != side(e[1])]
    assert len(cut) == 3
    hd = diam(G)
    return N, theta, hd

if __name__ == '__main__':
    rng = random.Random(1)
    for s in [3, 6, 9, 12]:
        for L in sorted({1, s, 2 * s + 1}):
            N, theta, hd = check(s, 8 if s < 12 else 3, rng, L)
            print(f"s={s} L={L} N={N} theta={theta} hopdiam={hd}")
    print("all passed")
