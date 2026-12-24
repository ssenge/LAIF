"""Exact check of the Steiner-hub family S(n, delta): the multicast game in which one node h holds no player.

Nodes: t = 0, players 1..n, non-player node h = n+1.
Edges: {t, i} of cost 4 (i = 1..n), {h, i} of cost 1+delta (i = 1..n), {t, h} of cost 3.
In every order every player takes its edge {t, i}; the outcome costs 4n; OPT = 3 + n(1+delta) (the tree through h).
Ratio 4n / (3 + n(1+delta)), which tends to 4n/(n+3) and then to 4.
Usage: python steiner_hub.py [N] [delta numerator] [delta denominator]   (Python 3, standard library only)
"""
import itertools, sys
from fractions import Fraction as F

def run(n, delta):
    h = n + 1
    cost = {}
    for i in range(1, n + 1):
        cost[frozenset((0, i))] = F(4)
        cost[frozenset((h, i))] = 1 + delta
    cost[frozenset((0, h))] = F(3)
    adj = {u: [] for u in range(n + 2)}
    for e in cost:
        a, b = tuple(e); adj[a].append(b); adj[b].append(a)
    def paths(s):
        out = []
        def rec(u, seen, cur):
            if u == 0:
                out.append(tuple(cur)); return
            for v in adj[u]:
                if v not in seen:
                    cur.append(frozenset((u, v))); rec(v, seen | {v}, cur); cur.pop()
        rec(s, {s}, [])
        return out
    P = {s: paths(s) for s in range(1, n + 1)}
    direct = {s: (frozenset((0, s)),) for s in range(1, n + 1)}
    for order in itertools.permutations(range(1, n + 1)):
        x = {}
        for t in order:
            vals = [sum(cost[e] / (x.get(e, 0) + 1) for e in p) for p in P[t]]
            m = min(vals)
            assert vals.count(m) == 1 and P[t][vals.index(m)] == direct[t], ("order", order, t)
            for e in direct[t]:
                x[e] = x.get(e, 0) + 1
    edges = list(cost)
    best = None
    for r in range(n, len(edges) + 1):
        for sub in itertools.combinations(edges, r):
            comp = list(range(n + 2))
            def f(a):
                while comp[a] != a:
                    a = comp[a]
                return a
            for e in sub:
                a, b = tuple(e); comp[f(a)] = f(b)
            if all(f(i) == f(0) for i in range(1, n + 1)):
                c = sum(cost[e] for e in sub)
                if best is None or c < best:
                    best = c
    assert best == 3 + n * (1 + delta)
    return best, F(4 * n) / best

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    delta = F(int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else F(1, 1000)
    for n in range(2, N + 1):
        opt, r = run(n, delta)
        print(f"n={n}: every order ends in the star of cost {4*n}; OPT = {opt}; ratio = {float(r):.6f}; 4n/(n+3) = {4*n/(n+3):.6f}")
    print("all checks passed")
