"""Clustering (2k-1)-spanners (algorithm of [2] in the README) with the quantum search cost of each step.

Weighted graphs (distinct weights). Phase i < k: sample each cluster of R_{i-1} with probability n^{-1/k}. An active
vertex v outside a sampled cluster:
  (a) no sampled cluster adjacent: add the lightest edge to every adjacent cluster, v becomes inactive;
  (b) else: add the lightest edge e to a sampled cluster c', join c', and add the lightest edge to every cluster whose
      lightest edge is lighter than e.
Edges inside a cluster, to inactive vertices or to clusters v already took an edge to in this phase are ignored.
Last phase: every vertex adds the lightest edge to every adjacent cluster of R_{k-1}.
Cost model per vertex and phase: sqrt(d_v) for the minimum over sampled clusters, plus sqrt(d_v * (a + 1)) for the a
lightest edges of distinct clusters (minimum finding with types). Asserts: every edge of G has stretch <= 2k-1 in H,
and reports |H| / (k n^{1+1/k}) and cost / (k n^{1/(2k)} sqrt(mn)), against the n^{1/k} sqrt(mn) form.
usage: check.py [seed]"""
import sys, math, random, heapq


def gnp(n, p, rng):
    adj = [dict() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < p:
                w = rng.random()
                adj[i][j] = w; adj[j][i] = w
    return adj


def polarity(q, rng):
    pts = [(a, b, 1) for a in range(q) for b in range(q)] + [(a, 1, 0) for a in range(q)] + [(1, 0, 0)]
    adj = [dict() for _ in pts]
    for i, x in enumerate(pts):
        for j in range(i + 1, len(pts)):
            y = pts[j]
            if (x[0] * y[0] + x[1] * y[1] + x[2] * y[2]) % q == 0:
                w = rng.random(); adj[i][j] = w; adj[j][i] = w
    return adj


def spanner(adj, k, rng, unit=False):
    n = len(adj)
    W = (lambda v, x: (1, min(v, x), max(v, x))) if unit else (lambda v, x: adj[v][x])
    cl = list(range(n))           # cluster id of each active vertex, None if inactive
    H, cost = set(), 0.0
    p = n ** (-1 / k)
    for i in range(1, k):
        ids = set(c for c in cl if c is not None)
        sampled = {c for c in ids if rng.random() < p}
        new = [c if (c is not None and c in sampled) else None for c in cl]
        for v in range(n):
            if cl[v] is None or cl[v] in sampled:
                continue
            d = len(adj[v])
            best = {}  # lightest edge per adjacent cluster (other than v's own)
            for x in adj[v]:
                c = cl[x]
                if c is None or c == cl[v]:
                    continue
                e = (W(v, x), x)
                if c not in best or e < best[c]:
                    best[c] = e
            samp = [(e, c) for c, e in best.items() if c in sampled]
            cost += math.sqrt(max(d, 1))
            if not samp:
                for c, (w, x) in best.items():
                    H.add(frozenset((v, x)))
                cost += math.sqrt(max(d, 1) * (len(best) + 1))
            else:
                (w0, x0), c0 = min(samp)
                H.add(frozenset((v, x0))); new[v] = c0
                light = [(c, e) for c, e in best.items() if e[0] < w0 and c != c0]
                for c, (w, x) in light:
                    H.add(frozenset((v, x)))
                cost += math.sqrt(max(d, 1) * (len(light) + 1))
        cl = new
    for v in range(n):
        best = {}
        for x in adj[v]:
            c = cl[x]
            if c is None or c == cl[v]:
                continue
            e = (W(v, x), x)
            if c not in best or e < best[c]:
                best[c] = e
        for c, (w, x) in best.items():
            H.add(frozenset((v, x)))
        cost += math.sqrt(max(len(adj[v]), 1) * (len(best) + 1))
    return H, cost


def check_stretch(adj, H, k, unit):
    n = len(adj)
    hadj = [dict() for _ in range(n)]
    for e in H:
        a, b = tuple(e); hadj[a][b] = adj[a][b]; hadj[b][a] = adj[a][b]
    worst = 0.0
    for s in range(n):
        dist = {s: 0.0}; pq = [(0.0, s)]
        while pq:
            d0, u = heapq.heappop(pq)
            if d0 > dist[u]:
                continue
            for x, w in hadj[u].items():
                w = 1.0 if unit else w
                if d0 + w < dist.get(x, math.inf):
                    dist[x] = d0 + w; heapq.heappush(pq, (d0 + w, x))
        for x, w in adj[s].items():
            w = 1.0 if unit else w
            r = dist.get(x, math.inf) / w
            assert r <= 2 * k - 1 + 1e-9, (s, x, r)
            worst = max(worst, r)
    return worst


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    rng = random.Random(seed)
    graphs = [("gnp 300 0.5", gnp(300, 0.5, rng)), ("gnp 500 0.3", gnp(500, 0.3, rng)),
              ("polarity q=19", polarity(19, rng)), ("gnp 600 0.1", gnp(600, 0.1, rng))]
    print(f"{'graph':14} {'k':>2} {'w':>2} {'n':>4} {'m':>6} {'|H|':>6} {'stretch':>7} {'|H|/kn^(1+1/k)':>14} "
          f"{'cost/kn^(1/2k)√mn':>17} {'cost/kn^(1/k)√mn':>16}")
    for name, adj in graphs:
        n = len(adj); m = sum(map(len, adj)) // 2
        for k in (2, 3):
            for unit in (True, False):
                H, cost = spanner(adj, k, rng, unit)
                st = check_stretch(adj, H, k, unit)
                b = k * n ** (1 / (2 * k)) * math.sqrt(m * n); b0 = k * n ** (1 / k) * math.sqrt(m * n)
                print(f"{name:14} {k:2d} {'u' if unit else 'w':>2} {n:4d} {m:6d} {len(H):6d} {st:7.2f} "
                      f"{len(H) / (k * n ** (1 + 1 / k)):14.3f} {cost / b:17.3f} {cost / b0:16.3f}")


if __name__ == "__main__":
    main()
