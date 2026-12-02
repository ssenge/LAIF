"""Checks for the increase-only family G_inc(M) of README.md, Theorem 4 (batches of increases).

As G(M) of gadget.py, but s reaches v_1..v_N through a binary tree R in heap layout (root s = 1, leaves
N..2N-1, leaf N+i is v_i), with leaf-edge weights padded so that every leaf is at distance K = ceil(log2 N)
from s, and w(s,v_i) edges removed. H = 2W + l + K + 2. Batch i: every edge from a node on the root-leaf path of
v_i to the sibling of the next path node gets weight H (depth(v_i) <= K increases), plus increases on pendant pads
at s (weight 1 -> 2) so that the batch has exactly alpha changes.

Asserted:
 (1) before: d(s, x_j) = K + W + min_i M[i][j] + l + 1; after batch i: d'(s, x_j) = K + W + M[i][j] + l + 1;
 (2) hop diameter <= 2h + K + 5;
 (3), (4) as in gadget.py (P and its moving cut are unchanged; every changed edge has both ends in Q);
 (5) node count 1 + (2N - 2) + p + |P| + pads with |P| = p(l+1) + 2(l+1) - 1, and weights <= H.
"""
import math, random
from gadget import dijkstra, ecc, boundary, lo_hi, in_B, H64, run_full, run_bob


def build_inc(N, p, h, W, M, pad):
    l = 2 ** h - 1
    K = max(1, math.ceil(math.log2(N))) if N > 1 else 1
    H = 2 * W + l + K + 2
    adj = {}

    def add(u, v, w):
        adj.setdefault(u, {})[v] = w
        adj.setdefault(v, {})[u] = w

    def node(x):
        if x == 1:
            return 's'
        if x >= N:
            return ('v', x - N)
        return ('R', x)

    def depth(x):
        return x.bit_length() - 1

    for x in range(2, 2 * N):
        w = 1 + (K - depth(x) if x >= N else 0)
        add(node(x // 2), node(x), w)
    for k in range(pad):
        add('s', ('pad', k), 1)
    for i in range(N):
        for j in range(p):
            add(('v', i), ('a', j), W + M[i][j])
    for j in range(p):
        add(('a', j), ('c', j, 0), 1)
        for c in range(l):
            add(('c', j, c), ('c', j, c + 1), 1)
    for c in range(l + 1):
        for j in range(p):
            add(('T', 0, c), ('c', j, c), H)
    for k in range(1, h + 1):
        for idx in range(2 ** (h - k)):
            for ch in (2 * idx, 2 * idx + 1):
                add(('T', k, idx), ('T', k - 1, ch), H)
    batches = []
    for i in range(N):
        x, ch = N + i, []
        while x > 1:
            ch.append((node(x // 2), node(x ^ 1)))
            x //= 2
        batches.append(ch)
    return adj, l, H, K, batches


if __name__ == "__main__":
    random.seed(12)
    for (N, p, h, W) in [(3, 2, 1, 4), (6, 4, 2, 8), (10, 6, 3, 16), (20, 8, 4, 32), (12, 16, 5, 64), (16, 5, 3, 16)]:
        M = [[random.randrange(W) for _ in range(p)] for _ in range(N)]
        alpha = max(1, math.ceil(math.log2(N)))
        adj, l, H, K, batches = build_inc(N, p, h, W, M, pad=alpha)
        s = 's'
        d0 = dijkstra(adj, s)
        for j in range(p):
            assert d0[('c', j, l)] == K + W + min(M[i][j] for i in range(N)) + l + 1
        for i in range(N):
            ch = batches[i]
            assert len(ch) <= K
            old = {e: adj[e[0]][e[1]] for e in ch}
            pads = [('s', ('pad', k)) for k in range(alpha - len(ch))]
            for (u, v) in ch:
                assert u[0] != 'c' and u[0] != 'T' and v[0] != 'c' and v[0] != 'T'
                assert H > adj[u][v]
                adj[u][v] = adj[v][u] = H
            for (u, v) in pads:
                adj[u][v] = adj[v][u] = 2
            d1 = dijkstra(adj, s)
            for j in range(p):
                assert d1[('c', j, l)] == K + W + M[i][j] + l + 1, (i, j)
            for (u, v), w in old.items():
                adj[u][v] = adj[v][u] = w
            for (u, v) in pads:
                adj[u][v] = adj[v][u] = 1
        D = max(ecc(adj, u) for u in adj)
        assert D <= 2 * h + K + 5, (D, h, K)
        worst = 0
        for t in range(l):
            bd = boundary(adj, l, t)
            for (w, u) in bd:
                assert w[0] == 'T' and u[0] == 'T' and w[1] == u[1] - 1 and lo_hi(w)[1] < t <= lo_hi(u)[1]
            assert len(bd) <= max(h - 1, 0)
            worst = max(worst, len(bd))
        init = {u: H64('init', u, random.random()) for u in adj}
        full = run_full(adj, init, l)
        msgs = run_bob(adj, {u: init[u] for u in adj if in_B(u, 0)}, l, full)
        assert msgs <= l * max(h - 1, 0)
        nP = p * (l + 1) + 2 * (l + 1) - 1
        assert len(adj) == 1 + (2 * N - 2) + p + nP + alpha
        assert max(w for u in adj for w in adj[u].values()) <= H
        print(f"N={N} p={p} l={l} h={h} K={K} W={W} n={len(adj)} hopdiam={D} max_boundary={worst} ok")
