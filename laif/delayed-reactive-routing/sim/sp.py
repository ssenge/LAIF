"""Exact simulation for README.md, Theorem 12: balanced series-parallel networks with local delayed tables.

Random balanced series-parallel networks of capacity c: a single edge of capacity c; a series composition of two
balanced networks of capacity c; or a parallel composition of k >= 2 branches, each an edge of capacity c/k followed
by a balanced network of capacity c/k (or nothing). Free-flow times 0. Inflow c at s from time 0 into the empty
network. A node with several outgoing edges (a split; all of them have the same capacity) has a local table with the
rule of Theorem 5 and sends its inflow along A_v(theta - Delta); every edge has a point queue at its entrance
(q' = g - nu_e while q > 0 or g > nu_e, outflow nu_e if q > 0, else min(g, nu_e)); a merge node adds its inflows.
With phi_v = (capacity into split v) / c and k_v its number of outgoing edges, asserted on random instances:
  (1) edges that do not leave a split never hold a queue;
  (2) at every event, every split v satisfies Q_v <= k_v * (capacity into v) * Delta;
  (3) the late average waiting time W (total queue / c, averaged over the last third) satisfies
      sum_v phi_v (k_v - 1) Delta / 2 - Delta / 20 <= W <= sum_v phi_v k_v Delta.
"""
from fractions import Fraction as F
import random


class Net:
    def __init__(self): self.n = 0; self.edges = []
    def node(self): self.n += 1; return self.n - 1


def gen(net, s, t, c, depth, rng):
    r = rng.random()
    if depth == 0 or r < 0.25:
        net.edges.append((s, t, c)); return
    if r < 0.55:
        w = net.node(); gen(net, s, w, c, depth - 1, rng); gen(net, w, t, c, depth - 1, rng); return
    k = rng.randint(2, 3)
    for _ in range(k):
        if rng.random() < 0.5:
            net.edges.append((s, t, c / k))
        else:
            w = net.node(); net.edges.append((s, w, c / k)); gen(net, w, t, c / k, depth - 1, rng)


def topo(n, edges):
    indeg = [0] * n
    for a, b_, _ in edges: indeg[b_] += 1
    order = [v for v in range(n) if indeg[v] == 0]; i = 0
    while i < len(order):
        v = order[i]; i += 1
        for a, b_, _ in edges:
            if a == v:
                indeg[b_] -= 1
                if indeg[b_] == 0: order.append(b_)
    return order


def run(net, s, t, c, D, T):
    E = net.edges; ne = len(E); out = {v: [e for e in range(ne) if E[e][0] == v] for v in range(net.n)}
    order = topo(net.n, E)
    splits = [v for v in range(net.n) if len(out[v]) >= 2]
    assert all(len({E[e][2] for e in out[v]}) == 1 for v in splits)
    cin = {v: sum(E[e][2] for e in out[v]) for v in splits}
    q = [F(0)] * ne; tt = F(0); A = {v: out[v][0] for v in splits}; C = dict(A); up = []
    intQ = F(0); ok = True
    while tt < T:
        while up and up[0][0] <= tt:
            _, v, e = up.pop(0); C[v] = e
        inflow = {v: F(0) for v in range(net.n)}; inflow[s] = c
        g = [F(0)] * ne; rate = [F(0)] * ne
        for v in order:
            if v == t: continue
            for e in out[v]:
                g[e] = inflow[v] if (len(out[v]) == 1 or e == C[v]) else F(0)
                nue = E[e][2]
                rate[e] = g[e] - nue if (q[e] > 0 or g[e] > nue) else F(0)
                inflow[E[e][1]] += nue if q[e] > 0 else min(g[e], nue)
        for e in range(ne):
            if len(out[E[e][0]]) == 1 and (q[e] > 0 or rate[e] > 0): ok = False                  # (1)
        for v in splits:
            key = lambda e: (q[e] / E[e][2], rate[e] / E[e][2], e)
            best = min(out[v], key=key)
            if key(best)[:2] < key(A[v])[:2]: A[v] = best; up.append((tt + D, v, best)); up.sort(key=lambda x: x[0])
            if sum(q[e] for e in out[v]) > len(out[v]) * cin[v] * D: ok = False               # (2)
        cand = [T] + ([up[0][0]] if up else [])
        for v in splits:
            a = A[v]
            for e in out[v]:
                if q[e] > 0 and rate[e] < 0: cand.append(tt - q[e] / rate[e])
                if e != a and rate[e] < rate[a] and q[e] > q[a]: cand.append(tt + (q[e] - q[a]) / (rate[a] - rate[e]))
        t1 = min(cand); hh = t1 - tt
        if tt >= 2 * T / 3: intQ += (2 * sum(q) + sum(rate) * hh) / 2 * hh
        q = [q[e] + rate[e] * hh for e in range(ne)]; tt = t1
    lo = sum(cin[v] / c * (len(out[v]) - 1) * D / 2 for v in splits)
    hi = sum(cin[v] / c * len(out[v]) * D for v in splits)
    return intQ / (T / 3) / c, lo, hi, ok, len(splits)


if __name__ == "__main__":
    rng = random.Random(19); runs = 0
    while runs < 25:
        net = Net(); s = net.node(); t = net.node(); c = F(rng.choice([6, 12, 36]))
        gen(net, s, t, c, 3, rng)
        if not any(sum(1 for e in net.edges if e[0] == v) >= 2 for v in range(net.n)): continue
        D = F(rng.randint(1, 4), rng.randint(1, 2))
        W, lo, hi, ok, ns = run(net, s, t, c, D, 300 * D)
        assert ok, 'invariant'
        assert lo - D / 20 <= W <= hi, (float(W / D), float(lo / D), float(hi / D))
        runs += 1
        print(ns, 'splits; W/Delta', round(float(W / D), 3), 'bounds', round(float(lo / D), 3), round(float(hi / D), 3))
    print('ok', runs, 'runs')
