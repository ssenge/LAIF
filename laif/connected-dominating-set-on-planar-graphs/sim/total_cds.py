"""Check of the total-domination version: T total dominating, cells, H on T, edge key
(cost, max id, min id) with cost = number of realizing endpoints outside T, delete the largest key
of every H-cycle of length <= L. Asserts: K connected, girth > L, K contains the minimum spanning
tree of H, S is a connected dominating set, |S| <= (2 + 4/(L-1)) |T|."""
import networkx as nx, numpy as np
from scipy.spatial import Delaunay

def planar(n, rng, drop):
    pts = rng.random((n, 2)); G = nx.Graph(); G.add_nodes_from(range(n))
    for s in Delaunay(pts).simplices:
        for i in range(3):
            G.add_edge(int(s[i]), int(s[(i + 1) % 3]))
    G.remove_edges_from([e for e in G.edges if rng.random() < drop])
    G = G.subgraph(max(nx.connected_components(G), key=len)).copy()
    return nx.convert_node_labels_to_integers(G)

def total_ds(G, rng):
    T = set(nx.dominating_set(G, start_with=int(rng.integers(len(G)))))
    for t in sorted(T):
        if not any(u in T for u in G[t]):
            T.add(int(rng.choice(list(G[t]))))
    assert all(any(u in T for u in G[v]) for v in G)
    return T

def run(G, L, rng):
    ids = {v: int(i) for v, i in zip(G.nodes, rng.permutation(len(G)))}
    T = total_ds(G, rng)
    cell = {v: (v if v in T else min((u for u in G[v] if u in T), key=ids.get)) for v in G}
    H = nx.Graph(); H.add_nodes_from(T); best = {}
    for x, y in G.edges:
        a, b = cell[x], cell[y]
        if a == b: continue
        k = frozenset((a, b)); c = (x not in T) + (y not in T)
        cand = (c, tuple(sorted((ids[x], ids[y]))), (x, y))
        if k not in best or cand[:2] < best[k][:2]:
            best[k] = cand
    for k, (c, _, _) in best.items():
        a, b = tuple(k)
        H.add_edge(a, b, key=(c, max(ids[a], ids[b]), min(ids[a], ids[b])), weight=c)
    key = lambda u, v: H[u][v]["key"]
    R = set()
    for cyc in nx.simple_cycles(H, length_bound=L):
        es = [(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))]
        R.add(frozenset(max(es, key=lambda e: key(*e))))
    K = H.copy(); K.remove_edges_from([tuple(r) for r in R])
    assert nx.is_connected(K) and nx.girth(K) > L
    for u, v in H.edges: k3 = H[u][v]["key"]; H[u][v]["w2"] = (k3[0] * len(G) + k3[1]) * len(G) + k3[2]
    M = nx.minimum_spanning_tree(H, weight="w2")
    assert all(K.has_edge(u, v) for u, v in M.edges)
    c = nx.number_connected_components(G.subgraph(T))
    assert M.size(weight="weight") <= 2 * (c - 1) <= len(T) - 2
    S = set(T)
    for u, v in K.edges:
        S.update(best[frozenset((u, v))][2])
    assert nx.is_dominating_set(G, S) and nx.is_connected(G.subgraph(S))
    assert len(S) <= (2 + 4 / (L - 1)) * len(T) + 1e-9
    return len(T), len(S)

rng = np.random.default_rng(7); worst = 0
for n in (40, 120, 300):
    for drop in (0.0, 0.35, 0.5):
        for L in (3, 4, 6, 8):
            for _ in range(3):
                t, s = run(planar(n, rng, drop), L, rng); worst = max(worst, s / t)
print("ok, max |S|/|T| = %.3f" % worst)
