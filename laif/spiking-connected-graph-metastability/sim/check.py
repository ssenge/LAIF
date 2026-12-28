"""Checks of the lemmas in proofs/PROOFS.md on small graphs, and exact extinction times. One core, a few seconds."""
import random, itertools, math
import numpy as np, networkx as nx
R = random.Random(1)
GRAPHS = {"path6": nx.path_graph(6), "cycle7": nx.cycle_graph(7), "star6": nx.star_graph(5),
          "grid3x3": nx.convert_node_labels_to_integers(nx.grid_2d_graph(3, 3)), "K4": nx.complete_graph(4)}
for i in range(4): GRAPHS[f"tree{i}"] = nx.random_labeled_tree(8, seed=i)

def spike(G, S, i): return (S - {i}) | set(G[i]) if i in S else S

def blocks(G):                                   # Lemma 1
    mm = sorted(nx.maximal_matching(G)); X = [a for a, b in mm]; Y = [b for a, b in mm]
    B = [{a, b} for a, b in mm]
    for u in G:
        if u not in X and u not in Y:
            j = next(j for j, e in enumerate(mm) if set(e) & set(G[u])); B[j].add(u)
    U = [u for u in G if u not in X and u not in Y]
    dl = max(d for _, d in G.degree())
    assert sum(map(len, B)) == len(G) and all(2 <= len(b) <= 2*dl and nx.is_connected(G.subgraph(b)) for b in B)
    return X, Y, U, B

def test_sync():                                 # Lemma 6, all initial sets
    n = 0
    for G in GRAPHS.values():
        X, Y, U, B = blocks(G)
        for _ in range(20):
            w = [R.sample(P, len(P)) for P in (U, X, Y, X)]
            ends = set()
            for r in range(1, len(G)+1):
                for S in itertools.combinations(G, r):
                    S = set(S)
                    if not all(S & b for b in B): continue
                    for i in itertools.chain(*w): S = spike(G, S, i)
                    ends.add(frozenset(S)); n += 1
            assert len(ends) == 1 and set(U) | set(Y) <= next(iter(ends))
    print("sync ok, starts", n)

def perc(S, bad, m, start):                      # Y_0..Y_m ; bad = set of (B,j) with G_j(B) failing
    Y = [set(start)]
    for j in range(m):
        Y.append({B for B in S if (B, j) not in bad and
                  any(b in Y[-1] and (b, j) not in bad for b in [B, *S[B]])})
    return Y

def test_contour():                              # Lemma 3: size/charging, square-connectivity, level bound
    cnt = 0; worst = 0
    for _ in range(3000):
        M = R.randint(2, 9); S = nx.random_labeled_tree(M, seed=R.randint(0, 10**9)) if R.random() < .6 else nx.path_graph(M)
        D = max(2, max(d for _, d in S.degree())); m = R.randint(1, 9); p = R.choice([.1, .2, .3, .45])
        bad = {(B, j) for B in S for j in range(m) if R.random() < p}
        Y = perc(S, bad, m, S); dead = {(B, j) for j in range(m+1) for B in S if B not in Y[j]}
        # self-duality (reversed slots), path-wise
        A = set(R.sample(list(S), R.randint(1, M))); T = set(R.sample(list(S), R.randint(1, M)))
        assert bool(perc(S, bad, m, A)[m] & T) == bool(perc(S, {(B, m-1-j) for B, j in bad}, m, T)[m] & A)
        Pi = nx.Graph(); Pi.add_nodes_from((B, j) for B in S for j in range(m+1))
        Pi.add_edges_from(((B, j), (c, j)) for B, c in S.edges for j in range(m+1))
        Pi.add_edges_from(((B, j), (B, j+1)) for B in S for j in range(m))
        Obad = {(B, j+1) for B in S for j in range(m) if any((b, j) in bad for b in [B, *S[B]])}
        Q = set(); tot = 0; seen = set()
        for C in nx.connected_components(Pi.subgraph(dead)):
            top = [B for B, j in C if j == m]
            if not top: continue
            K = nx.node_connected_component(Pi.subgraph(set(Pi) - C), (0, 0))
            assert all((B, 0) in K for B in S)
            bd = {frozenset(e) for e in Pi.edges if (e[0] in C and e[1] in K) or (e[1] in C and e[0] in K)}
            assert not bd & seen; seen |= bd; tot += len(bd); assert len(bd) >= len(top)
            for e in bd:
                (a, i), (b, j) = sorted(e, key=lambda v: v[1])
                if i != j: Q.add((b, j))
                elif i < m: Q |= {(a, i+1), (b, i+1)}
            H = nx.Graph(); H.add_nodes_from(bd)
            for B, c in S.edges:
                for j in range(m):
                    sq = [frozenset(x) for x in (((B,j),(c,j)), ((B,j+1),(c,j+1)), ((B,j),(B,j+1)), ((c,j),(c,j+1)))]
                    on = [x for x in sq if x in bd]; assert len(on) % 2 == 0
                    H.add_edges_from(itertools.combinations(on, 2))
            assert nx.is_connected(H)
            for B in top:
                a = max(j for j in range(m) if (B, j) in K and (B, j+1) in C); assert len(bd) >= min(M, m-a)
            cnt += 1
        if tot:
            b = len(Q & Obad); assert tot <= (2+2*D)*b; worst = max(worst, tot/((2+2*D)*b))
    print("contours ok", cnt, "worst ratio", round(worst, 3))

def test_cross():                                # Lemma 4: path started at its end
    n = 0
    for _ in range(20000):
        r, m = R.randint(1, 7), R.randint(1, 9); S = nx.path_graph(r); p = R.choice([.05, .15, .3])
        bad = {(B, j) for B in S for j in range(m) if R.random() < p}
        a = perc(S, bad, m, {0})[m]; f = perc(S, bad, m, S)[m]
        if a and 0 in f: assert 0 in a; n += 1
    print("crossing ok", n)

def test_blocks():                               # Lemma 2: domination of the percolation, plus monotonicity in edges and duality
    n = bads = 0
    for G in GRAPHS.values():
        B = blocks(G)[3]; bl = {v: k for k, b in enumerate(B) for v in b}
        Gam = nx.Graph(); Gam.add_nodes_from(range(len(B))); Gam.add_edges_from((bl[u], bl[v]) for u, v in G.edges if bl[u] != bl[v])
        assert nx.is_connected(Gam)
        T0 = nx.minimum_spanning_tree(G)
        for _ in range(150):
            st = set(R.sample(list(G), R.randint(1, len(G)))); S = set(st); S1 = set(st); gam, T = .004, 25; allr = []
            for slot in range(3):
                k = np.random.default_rng(R.randint(0, 2**32)).poisson((1+gam)*len(G)*T)
                rings = [(R.choice(list(G)), R.random() < gam/(1+gam)) for _ in range(k)]; allr += rings
                good = []
                for b in B:
                    H = G.subgraph(b); ok = not any(l and i in b for i, l in rings)
                    for z in b if ok else ():
                        s, sp = {z}, set()
                        for i, l in rings:
                            if i in s and i in b: sp.add(i); s = spike(H, s, i)
                        ok &= sp == set(b)
                    good.append(ok)
                Y = {j for j in range(len(B)) if S & B[j]}
                for i, l in rings:
                    S = S - {i} if l else spike(G, S, i); S1 = S1 - {i} if l else spike(T0, S1, i)
                    assert S1 <= S
                for j in range(len(B)):
                    if good[j] and any(c in Y and good[c] for c in [j, *Gam[j]]): assert S & B[j]; n += 1
                bads += good.count(False)
            V = set(R.sample(list(G), 2)); Z = set(V)
            for i, l in reversed(allr): Z = Z - {i} if l or not (set(G[i]) & Z) else Z | {i}
            assert bool(S & V) == bool(st & Z)
    print("block domination, edge monotonicity, duality ok", n, "bad", bads)

def exact(G, g):                                 # E tau, E tau^2/(2 (E tau)^2) from the full state
    N = len(G); nb = [sum(1 << j for j in G[i]) for i in range(N)]; n = 1 << N
    from scipy.sparse import lil_matrix; from scipy.sparse.linalg import splu
    Q = lil_matrix((n-1, n-1))
    for s in range(1, n):
        for i in range(N):
            if s >> i & 1:
                Q[s-1, s-1] += 1+g
                for t, r in (((s & ~(1 << i)) | nb[i], 1), (s & ~(1 << i), g)):
                    if t: Q[s-1, t-1] -= r
    lu = splu(Q.tocsc()); m1 = lu.solve(np.ones(n-1)); m2 = lu.solve(2*m1)
    return m1[-1], m2[-1]/(2*m1[-1]**2), m1[0]/m1[-1]

if __name__ == "__main__":
    test_sync(); test_contour(); test_cross(); test_blocks()
    for g in (.3, .1):
        for name, f in (("path", nx.path_graph), ("cycle", nx.cycle_graph), ("star", lambda n: nx.star_graph(n-1))):
            out = [(n, *exact(f(n), g)) for n in (4, 6, 8, 10)]
            print(g, name, " ".join(f"N={n}: logE/N={math.log(a)/n:.3f} E={a:.3g} m2/2E^2={b:.4f} one/all={c:.3f};" for n, a, b, c in out))
        a, b, c = exact(GRAPHS["grid3x3"], g); print(g, "grid3x3", f"E={a:.4g} m2/2E^2={b:.4f} one/all={c:.3f}")
