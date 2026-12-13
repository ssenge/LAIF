"""Check of the table rule for the CONGEST connection step.

Setting: G planar, T a total dominating set, cells v -> min-ID T-vertex in N[v]. Every G-edge xy
between two cells is its own edge of the multigraph H (no deduplication), with key
(cost, ids), cost = number of ends outside T. Reference: an H-edge is deleted iff its ends are
joined by a path of at most L-1 strictly lighter H-edges (equivalently it is the maximum of an
H-cycle of length <= L; parallel edges give 2-cycles).

Table rule: fix any linear order of V(G). F[v,s][m,t,h] is the least maximum key over special
walk pieces from v in state s to m in state t with h crossings and all vertices >= m in the
order. States: C at a centre, X at a member that came from its centre, Y at a member that came
over a crossing edge. The rule deletes xy (cells a,b) iff for some m, h1+h2 <= L-1 and a
compatible state pair, max(F[a,C][m,t1,h1], F[b,C][m,t2,h2]) < key(xy).
Asserts: rule == reference on every edge; kept graph connected with girth > L;
|S| < (2 + 4/(L-1))|T|. Prints the largest table (number of m per vertex)."""
import itertools
import networkx as nx
import numpy as np
from collections import deque
from scipy.spatial import Delaunay

INF = (99, 10**9, 10**9)
NEG = (-1, -1, -1)


def planar(n, rng, drop=0.35):
    pts = rng.random((n, 2)); G = nx.Graph(); G.add_nodes_from(range(n))
    for s in Delaunay(pts).simplices:
        for i in range(3):
            G.add_edge(int(s[i]), int(s[(i + 1) % 3]))
    G.remove_edges_from([e for e in G.edges if rng.random() < drop])
    return nx.convert_node_labels_to_integers(G.subgraph(max(nx.connected_components(G), key=len)).copy())


def total_ds(G, ids):
    T = set()
    for v in sorted(G, key=ids.get):            # greedy: dominate v by a neighbour
        if not any(u in T for u in G[v]):
            T.add(max(G[v], key=lambda u: (G.degree(u), ids[u])))
    return T


def run(G, L, rng, order_kind):
    ids = {v: int(i) for v, i in zip(G.nodes, rng.permutation(G.number_of_nodes()))}
    T = total_ds(G, ids)
    assert all(any(u in T for u in G[v]) for v in G)
    cell = {v: (v if v in T else min((u for u in G[v] if u in T), key=ids.get)) for v in G}
    cross = [(x, y) for x, y in G.edges if cell[x] != cell[y]]
    key = {}
    for x, y in cross:
        k = ((x not in T) + (y not in T), min(ids[x], ids[y]), max(ids[x], ids[y]))
        key[(x, y)] = key[(y, x)] = k
    # reference: lighter path of <= L-1 crossings between the cells
    adj = {a: [] for a in T}
    for x, y in cross:
        adj[cell[x]].append((cell[y], key[(x, y)])); adj[cell[y]].append((cell[x], key[(x, y)]))
    def lighter_close(a, b, k):
        dist = {a: 0}; q = deque([a])
        while q:
            u = q.popleft()
            if dist[u] == L - 1: continue
            for w, kk in adj[u]:
                if kk < k and w not in dist:
                    if w == b: return True
                    dist[w] = dist[u] + 1; q.append(w)
        return False
    ref = {(x, y) for x, y in cross if lighter_close(cell[x], cell[y], key[(x, y)])}
    # order
    if order_kind == "degree":
        seq = sorted(G, key=lambda v: (-G.degree(v), ids[v]))
    else:
        seq = sorted(G, key=ids.get)
    pos = {v: i for i, v in enumerate(seq)}
    states = {v: (("C",) if cell[v] == v else ("X", "Y")) for v in G}
    def succ(v, s):                     # transitions (w, t, crossing key or None)
        out = []
        if s == "C":
            for w in G[v]:
                if cell[w] == v and w != v: out.append((w, "X", None))
        if s in ("C", "X"):
            for w in G[v]:
                if cell[w] != cell[v]: out.append((w, "C" if cell[w] == w else "Y", key[(v, w)]))
        if s == "Y":
            out.append((cell[v], "C", None))
        return out
    # F[(v,s)] : dict (m,t,h) -> value ; DP over number of G-steps
    F = {(v, s): {(v, s, 0): NEG} for v in G for s in states[v]}
    for _ in range(3 * (L - 1) + 2):
        new = {vs: dict(tab) for vs, tab in F.items()}
        for (v, s) in F:
            for w, t, k in succ(v, s):
                for (m, tm, h), val in F[(w, t)].items():
                    if pos[m] > pos[v]: continue          # all vertices >= m
                    h2 = h + (k is not None)
                    if h2 > L - 1: continue
                    nv = max(val, k) if k is not None else val
                    old = new[(v, s)].get((m, tm, h2), INF)
                    if nv < old: new[(v, s)][(m, tm, h2)] = nv
        if new == F: break
        F = new
    ok_pair = {("C", "C"), ("X", "Y"), ("Y", "X")}
    def rule(x, y):
        A, B, k = F[(cell[x], "C")], F[(cell[y], "C")], key[(x, y)]
        byA = {}
        for (m, t, h), val in A.items(): byA.setdefault(m, []).append((t, h, val))
        for (m, t2, h2), v2 in B.items():
            for t1, h1, v1 in byA.get(m, ()):
                if (t1, t2) in ok_pair and h1 + h2 <= L - 1 and max(v1, v2) < k:
                    return True
        return False
    got = {(x, y) for x, y in cross if rule(x, y)}
    assert got == ref, (len(got ^ ref), L)
    K = nx.MultiGraph(); K.add_nodes_from(T)
    K.add_edges_from((cell[x], cell[y], (x, y)) for x, y in cross if (x, y) not in ref)
    assert nx.is_connected(K)
    Ks = nx.Graph(K)
    assert Ks.number_of_edges() == K.number_of_edges()          # no parallel edges survive
    assert nx.girth(Ks) > L
    S = set(T)
    for a, b, e in K.edges(keys=True): S.update(e)
    assert nx.is_dominating_set(G, S) and nx.is_connected(G.subgraph(S))
    assert len(S) < (2 + 4 / (L - 1)) * len(T), (len(S), len(T))
    width = max(len({m for (m, _, _) in tab}) for tab in F.values())
    return len(T), len(S), width


rng = np.random.default_rng(7)
for n in (40, 90, 160):
    for L in (3, 4, 6):
        for kind in ("degree", "random"):
            res = [run(planar(n, rng), L, rng, kind) for _ in range(3)]
            print(n, L, kind, "T,S,width", res)
print("ok")
