"""Exact simulation for README.md, Theorem 10: hierarchical routing with local delayed tables.

A complete b-ary tree of depth h with m = b^h leaves: the source s is the root, every internal node has b outgoing
edges, the edges at depth l (l = 0 at the root) have capacity b^(h-l-1) nu, and the leaf edges lead to t
(capacity nu). Internal free-flow times are 0 here (the theorem allows any). Inflow m nu at s. Every node v has a
table A_v over its outgoing edges, comparing their own queues q_e / nu_e (sticky lexicographic rule of Theorem 5),
and sends all its inflow at time theta to A_v(theta - Delta). An edge with inflow g has q' = g - nu_e while q > 0 or
g > nu_e, else 0, and outflow nu_e if q > 0, else min(g, nu_e). Events are exact (rational).
Asserted on random instances:
  (1) the time-average of the total queue over the last third of the run, divided by m nu, lies in
      [h (b - 1) Delta / 2 - err, h b Delta], err = Delta / 20 (finite-time slack of the lower bound);
  (2) for every node at every event, its edges other than the chosen one satisfy Lemma 7 (spread <= b nu_e Delta),
      and each node's total queue is at most b^2 nu_e Delta (Lemma 7 and the growth bound per node).
It also prints the observed per-level value, about (b - 1)(b + 2) Delta / (2b) per level.
"""
from fractions import Fraction as F
import random


def build(b, h, nu):
    edges = []; children = {}; nodes = ['s']; frontier = ['s']
    for l in range(h):
        nf = []
        for v in frontier:
            children[v] = []
            for j in range(b):
                w = 't' if l == h - 1 else f'{v}.{j}'
                children[v].append(len(edges)); edges.append((v, w, nu * b ** (h - l - 1)))
                if w != 't': nf.append(w); nodes.append(w)
        frontier = nf
    return nodes, edges, children


def run(b, h, nu, D, T):
    nodes, edges, ch = build(b, h, nu); m = b ** h; u = m * nu; ne = len(edges)
    q = [F(0)] * ne; t = F(0)
    A = {v: ch[v][0] for v in nodes}; C = dict(A); up = []
    intQ = F(0); ok = True
    while t < T:
        while up and up[0][0] <= t:
            _, v, e = up.pop(0); C[v] = e
        g = [F(0)] * ne; rate = [F(0)] * ne; inflow = {'s': u}
        for v in nodes:                                   # nodes are in BFS order
            for e in ch[v]:
                g[e] = inflow[v] if e == C[v] else F(0)
                nue = edges[e][2]
                rate[e] = g[e] - nue if (q[e] > 0 or g[e] > nue) else F(0)
                w = edges[e][1]
                if w != 't': inflow[w] = nue if q[e] > 0 else min(g[e], nue)
        for v in nodes:
            key = lambda e: (q[e] / edges[e][2], rate[e] / edges[e][2], e)
            best = min(ch[v], key=key)
            if key(best)[:2] < key(A[v])[:2]: A[v] = best; up.append((t + D, v, best)); up.sort(key=lambda x: x[0])
            nue = edges[ch[v][0]][2]; oth = [q[e] for e in ch[v] if e != C[v]]
            if max(oth) > min(oth) + b * nue * D or sum(q[e] for e in ch[v]) > b * b * nue * D: ok = False
        cand = [T] + ([up[0][0]] if up else [])
        for v in nodes:
            for e in ch[v]:
                if q[e] > 0 and rate[e] < 0: cand.append(t - q[e] / rate[e])
                a = A[v]
                if e != a:
                    ke, ka = q[e] / edges[e][2], q[a] / edges[a][2]; re, ra = rate[e] / edges[e][2], rate[a] / edges[a][2]
                    if re < ra and ke > ka: cand.append(t + (ke - ka) / (ra - re))
        t1 = min(cand); hh = t1 - t
        if t >= 2 * T / 3: intQ += (2 * sum(q) + sum(rate) * hh) / 2 * hh
        q = [q[e] + rate[e] * hh for e in range(ne)]; t = t1
    return intQ / (T / 3) / u, ok


if __name__ == "__main__":
    rng = random.Random(17); runs = 0
    for b, h in [(2, 1), (2, 2), (2, 3), (3, 2), (2, 4), (4, 2)]:
        for _ in range(2):
            nu = F(rng.randint(1, 3)); D = F(rng.randint(1, 6), rng.randint(1, 2))
            w, ok = run(b, h, nu, D, 90 * b * h * D)
            assert ok                                                                         # (2)
            assert h * (b - 1) * D / 2 - D / 20 <= w <= h * b * D, (b, h, float(w / D))       # (1)
            runs += 1
            print(b, h, 'wait/Delta', round(float(w / D), 4), 'per level', round(float(w / D) / h, 4),
                  'Theorem 5 value per level', round((b - 1) * (b + 2) / (2 * b), 4))
    print('ok', runs, 'runs')
