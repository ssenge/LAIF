"""Check of the CDS sketch: dominating set D, cluster minor H, drop the max-ID edge of every
H-cycle of length <= L, add <= 2 connectors per kept H-edge. Asserts: S is a connected dominating
set, kept H is connected with girth > L, and |S| <= |D| + 2|E_kept|."""
import random, sys
import networkx as nx
from scipy.spatial import Delaunay
import numpy as np

def planar(n, rng):
    pts = rng.random((n, 2)); G = nx.Graph(); G.add_nodes_from(range(n))
    for s in Delaunay(pts).simplices:
        for i in range(3):
            G.add_edge(int(s[i]), int(s[(i + 1) % 3]))
    drop = [e for e in G.edges if rng.random() < 0.35]      # sparser, still planar
    G.remove_edges_from(drop)
    return G.subgraph(max(nx.connected_components(G), key=len)).copy()

def run(G, L, rng):
    ids = {v: i for i, v in enumerate(rng.permutation(list(G.nodes)))}
    D = set(nx.dominating_set(G))
    cell = {v: (v if v in D else min((u for u in G[v] if u in D), key=ids.get)) for v in G}
    H = nx.Graph(); H.add_nodes_from(D); real = {}
    for x, y in G.edges:
        a, b = cell[x], cell[y]
        if a == b: continue
        k = (min(a, b, key=ids.get), max(a, b, key=ids.get))
        key = tuple(sorted((ids[x], ids[y])))
        if k not in real or key < real[k][0]:
            real[k] = (key, (x, y)); H.add_edge(*k)
    eid = lambda e: tuple(sorted((ids[e[0]], ids[e[1]])))
    R = set()
    for c in nx.simple_cycles(H, length_bound=L):
        es = [(c[i], c[(i + 1) % len(c)]) for i in range(len(c))]
        R.add(frozenset(max(es, key=eid)))
    K = nx.Graph(); K.add_nodes_from(D)
    K.add_edges_from(e for e in H.edges if frozenset(e) not in R)
    assert nx.is_connected(K)
    g = nx.girth(K)
    assert g > L, (g, L)
    S = set(D)
    for a, b in K.edges:
        k = (min(a, b, key=ids.get), max(a, b, key=ids.get))
        S.update(real[k][1])
    assert nx.is_dominating_set(G, S) and nx.is_connected(G.subgraph(S))
    assert len(S) <= len(D) + 2 * K.number_of_edges()
    return len(D), H.number_of_edges(), K.number_of_edges(), len(S)

rng = np.random.default_rng(1)
for n in (60, 150, 300):
    for L in (4, 6, 8):
        for _ in range(5):
            d, h, k, s = run(planar(n, rng), L, rng)
            assert k <= L / (L - 2) * max(d - 2, 1) + 1 or d < 3
        print(n, L, "D", d, "H", h, "kept", k, "S", s, "S/D %.2f" % (s / d))
print("ok")
