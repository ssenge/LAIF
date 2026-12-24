"""Exact check of the hub family H(n, eta) for myopic sequential play in the multicast game.

Graph: root t = 0, players 1..n (every non-root node), edges {0,i} of cost 2 for all i,
edges {1,j} of cost 1+eta for j >= 2; no other edges.
Rules: players arrive in an order; each takes a simple path to t minimising the sum of
c_e / (x_e + 1) (x_e = players already on e), and keeps it.
For n = 3..N the script checks, in exact rational arithmetic and for every order:
  * the minimiser is unique at every step (no ties) and is the direct edge,
  * hence the outcome is the star of cost 2n for every order,
  * OPT = 2 + (n-1)(1+eta) (minimum spanning tree, also by brute force over edge subsets for n <= 6),
  * both the star and the hub tree are Nash equilibria,
  * the ratio equals 2n / (2 + (n-1)(1+eta)).
Usage: python hub_family.py [N] [eta numerator] [eta denominator]   (Python 3, standard library only)
"""
import itertools, sys
from fractions import Fraction as F

def build(n, eta):
    cost = {}
    for i in range(1, n + 1):
        cost[frozenset((0, i))] = F(2)
    for j in range(2, n + 1):
        cost[frozenset((1, j))] = 1 + eta
    return cost

def simple_paths(cost, n, s):
    adj = {u: [] for u in range(n + 1)}
    for e in cost:
        a, b = tuple(e)
        adj[a].append(b); adj[b].append(a)
    out = []
    def rec(u, seen, cur):
        if u == 0:
            out.append(tuple(cur)); return
        for v in adj[u]:
            if v not in seen:
                cur.append(frozenset((u, v))); rec(v, seen | {v}, cur); cur.pop()
    rec(s, {s}, [])
    return out

def mst_cost(cost, n):
    comp = list(range(n + 1))
    def f(x):
        while comp[x] != x:
            x = comp[x]
        return x
    tot = F(0)
    for e, c in sorted(cost.items(), key=lambda kv: kv[1]):
        a, b = tuple(e)
        if f(a) != f(b):
            comp[f(a)] = f(b); tot += c
    return tot

def steiner_bruteforce(cost, n):
    edges = list(cost)
    best = None
    for r in range(n, len(edges) + 1):
        for sub in itertools.combinations(edges, r):
            comp = list(range(n + 1))
            def f(x):
                while comp[x] != x:
                    x = comp[x]
                return x
            for e in sub:
                a, b = tuple(e); comp[f(a)] = f(b)
            if all(f(i) == f(0) for i in range(1, n + 1)):
                c = sum(cost[e] for e in sub)
                if best is None or c < best:
                    best = c
    return best

def is_nash(cost, paths_of, profile):
    x = {}
    for p in profile:
        for e in p:
            x[e] = x.get(e, 0) + 1
    for i, p in enumerate(profile):
        cur = sum(cost[e] / x[e] for e in p)
        for q in paths_of[i + 1]:
            alt = sum(cost[e] / (x.get(e, 0) + (0 if e in p else 1)) for e in q)
            if alt < cur:
                return False
    return True

def run(n, eta):
    cost = build(n, eta)
    P = {s: simple_paths(cost, n, s) for s in range(1, n + 1)}
    direct = {s: (frozenset((0, s)),) for s in range(1, n + 1)}
    for order in itertools.permutations(range(1, n + 1)):
        x = {}
        for t in order:
            vals = [sum(cost[e] / (x.get(e, 0) + 1) for e in p) for p in P[t]]
            m = min(vals)
            assert vals.count(m) == 1, ("tie", order, t)
            assert P[t][vals.index(m)] == direct[t], ("not direct", order, t)
            for e in direct[t]:
                x[e] = x.get(e, 0) + 1
    star_cost = 2 * n
    opt = mst_cost(cost, n)
    assert opt == 2 + (n - 1) * (1 + eta)
    if n <= 6:
        assert steiner_bruteforce(cost, n) == opt
    star = [direct[s] for s in range(1, n + 1)]
    hub = [direct[1]] + [(frozenset((1, j)), frozenset((0, 1))) for j in range(2, n + 1)]
    assert is_nash(cost, P, star)
    assert is_nash(cost, P, hub)
    ratio = F(star_cost) / opt
    assert ratio == F(2 * n) / (2 + (n - 1) * (1 + eta))
    return opt, ratio

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    eta = F(int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else F(1, 1000)
    print("eta =", eta)
    for n in range(3, N + 1):
        opt, r = run(n, eta)
        print(f"n={n}: every order ends in the star of cost {2*n}; OPT = {opt}; ratio = {r} = {float(r):.6f}; 2n/(n+1) = {2*n/(n+1):.6f}")
    print("all checks passed")
