"""Checks for the one-bit variants of the lower-bound family (README.md, Theorems 5 and 6).

Communication graph: as in gadget.py (same topology, so the moving cut and the one-way simulation checked there
apply unchanged). Only the input labels differ, and all labels incident to the public part P are independent of M.

(A) Unweighted BFS on a marked subgraph. Present edges: s-pad, a_j-c_{j,0}, path edges, v_i-a_j iff M[i][j] = 1.
    Absent: tree and leaf edges, every s-v_i. Update i: mark s-v_i present (alpha = 1).
    Asserted: d'(s, x_j) = l + 3 if M[i][j] = 1, and d'(s, x_j) >= l + 5 (or infinite) if M[i][j] = 0.
(B) Approximate SSSP. Weights: s-pad 1, path and a_j-c_{j,0} edges 1, v_i-a_j K if M[i][j] = 1 else 3K, tree and
    leaf edges and s-v_i H = 3K + l + 3, K = ceil(2(l + 2)/eps). Update i: w(s, v_i) := 1 (a decrease).
    Asserted: with c = l + 2, d' = K + c if M[i][j] = 1, d' >= 3K + c if M[i][j] = 0, and (3 - eps)(K + c) < 3K + c,
    so every (3 - eps)-approximate output at x_j reveals M[i][j].
(C) Next hops (Theorem 9). Weights: s-pad, path, a_j-c_{j,0} 1, v_i-a_j 2 if M[i][j] = 1 else 4, tree edges and
    s-v_i H = l + 7, leaf edges t_c - c_{j,c} H for c < l and 1 for c = l, plus one public edge s - t_l of weight
    l + 4. Update i: w(s, v_i) := 1. Asserted: x_j has exactly one shortest-path neighbour, c_{j,l-1} if M[i][j] = 1
    and t_l otherwise; every weight is at most l + 7; with the edge s - t_l the moving cut of gadget.py has at most
    h boundary edges per round, and the one-way simulation of gadget.py reproduces the states on B_t for t <= l.
"""
import heapq, math, random
from collections import deque
from fractions import Fraction


def graph(N, p, h, M, pad, weight):
    """weight(kind, i, j) -> None (absent) or a positive weight."""
    l = 2 ** h - 1
    adj = {}

    def add(u, v, kind, i=None, j=None):
        w = weight(kind, i, j)
        adj.setdefault(u, {}); adj.setdefault(v, {})
        if w is not None:
            adj[u][v] = w; adj[v][u] = w

    for k in range(pad): add('s', ('pad', k), 'pad')
    for i in range(N):
        add('s', ('v', i), 'sv', i)
        for j in range(p): add(('v', i), ('a', j), 'va', i, j)
    for j in range(p):
        add(('a', j), ('c', j, 0), 'ac')
        for c in range(l): add(('c', j, c), ('c', j, c + 1), 'path')
    for c in range(l + 1):
        for j in range(p): add(('T', 0, c), ('c', j, c), 'tree')
    for k in range(1, h + 1):
        for idx in range(2 ** (h - k)):
            for ch in (2 * idx, 2 * idx + 1): add(('T', k, idx), ('T', k - 1, ch), 'tree')
    return adj, l


def dist(adj, s):
    d = {s: 0}; pq = [(0, s)]
    while pq:
        du, u = heapq.heappop(pq)
        if du > d[u]: continue
        for v, w in adj[u].items():
            if du + w < d.get(v, math.inf): d[v] = du + w; heapq.heappush(pq, (du + w, v))
    return d


def check(N, p, h, M, eps):
    l = 2 ** h - 1
    for i in range(N):
        bfs = lambda kind, a, b: (None if kind == 'tree' or (kind == 'sv' and a != i)
                                  or (kind == 'va' and M[a][b] == 0) else 1)
        adj, _ = graph(N, p, h, M, 2, bfs); d = dist(adj, 's')
        for j in range(p):
            dj = d.get(('c', j, l), math.inf)
            if M[i][j]: assert dj == l + 3
            else: assert dj >= l + 5
        c = l + 2; K = math.ceil(2 * c / eps); H = 3 * K + l + 3
        assert (3 - Fraction(eps)) * (K + c) < 3 * K + c
        wts = {'pad': 1, 'path': 1, 'ac': 1, 'tree': H}
        apx = lambda kind, a, b: (wts[kind] if kind in wts else (1 if a == i else H) if kind == 'sv'
                                  else (K if M[a][b] else 3 * K))
        adj, _ = graph(N, p, h, M, 2, apx); d = dist(adj, 's')
        for j in range(p):
            dj = d[('c', j, l)]
            if M[i][j]: assert dj == K + c
            else: assert dj >= 3 * K + c


def check_hop(N, p, h, M):
    import gadget
    l = 2 ** h - 1; H = l + 7; tl = ('T', 0, l)
    for i in range(N):
        wt = lambda kind, a, b: ({'pad': 1, 'path': 1, 'ac': 1, 'tree': H}[kind] if kind != 'sv' and kind != 'va'
                                 else (1 if a == i else H) if kind == 'sv' else (2 if M[a][b] else 4))
        adj, _ = graph(N, p, h, M, 2, wt)
        for j in range(p): adj[tl][('c', j, l)] = adj[('c', j, l)][tl] = 1
        adj['s'][tl] = adj[tl]['s'] = l + 4
        assert max(w for u in adj for w in adj[u].values()) == H
        d = dist(adj, 's')
        for j in range(p):
            x = ('c', j, l)
            nh = [u for u, w in adj[x].items() if d[u] + w == d[x]]
            assert nh == [('c', j, l - 1)] if M[i][j] else nh == [tl], (i, j, nh)
    for t in range(l):
        bd = gadget.boundary(adj, l, t)
        assert len(bd) <= h and all(w[0] == 'T' or (w, u) == ('s', tl) for w, u in bd), (t, bd)
    init = {u: gadget.H64('init', u) for u in adj}
    full = gadget.run_full(adj, init, l)
    gadget.run_bob(adj, init, l, full)


if __name__ == "__main__":
    rng = random.Random(7); runs = 0
    for (N, p, h) in [(3, 3, 1), (4, 5, 2), (6, 4, 3), (8, 7, 2), (5, 9, 4)]:
        for eps in (Fraction(1, 2), Fraction(1, 10), Fraction(1, 100)):
            for trial in range(12):
                q = rng.choice([0.1, 0.5, 0.9])
                M = [[int(rng.random() < q) for _ in range(p)] for _ in range(N)]
                if trial == 0: M = [[0] * p for _ in range(N)]
                if trial == 1: M = [[1] * p for _ in range(N)]
                check(N, p, h, M, eps); runs += 1
                if eps == Fraction(1, 2): check_hop(N, p, h, M)
    print('ok', runs, 'instances, all updates i, all outputs j')
