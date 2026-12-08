"""Exact simulation for README.md, Theorem 12: series-parallel networks with local delayed tables.

Random series-parallel networks of capacity c: a single edge of capacity c; a series composition of two networks of
capacity c; or a parallel composition of k >= 2 branches with capacities c_1 + ... + c_k = c, each an edge of
capacity c_i followed by a network of capacity c_i (or nothing). The first 25 instances are balanced (c_i = c/k), the
other 25 draw weights 1..4 for the c_i. Free-flow times 0. Inflow c at s from time 0 into the empty network. A node
with several outgoing edges (a split) has a local table with the rule of Theorem 5 on the queue times q_e/nu_e and
sends its inflow along A_v(theta - Delta); every edge has a point queue at its entrance (q' = g - nu_e while q > 0 or
g > nu_e, outflow nu_e if q > 0, else min(g, nu_e)); a merge node adds its inflows.
With c_v the capacity into split v, k_v its number of outgoing edges and L_v = sum_{i=1}^{k_v - 1} i nu_(i) over its
edge capacities in non-increasing order, asserted on random instances:
  (1) edges that do not leave a split never hold a queue;
  (2) at every event, every split v satisfies Q_v <= k_v c_v Delta;
  (3) the late average waiting time W (total queue / c, averaged over the last third) satisfies
      sum_v L_v Delta / c - Delta / 20 <= W <= sum_v k_v c_v Delta / c;
  (4) every holding of every table lasts at least Delta.
"""
from fractions import Fraction as F
import random


class Net:
    def __init__(self): self.n = 0; self.edges = []
    def node(self): self.n += 1; return self.n - 1


def gen(net, s, t, c, depth, rng, unequal=False):
    r = rng.random()
    if depth == 0 or r < 0.25:
        net.edges.append((s, t, c)); return
    if r < 0.55:
        w = net.node(); gen(net, s, w, c, depth - 1, rng, unequal); gen(net, w, t, c, depth - 1, rng, unequal); return
    k = rng.randint(2, 3)
    wts = [rng.randint(1, 4) if unequal else 1 for _ in range(k)]
    for x in wts:
        ci = c * x / sum(wts)
        if rng.random() < 0.5:
            net.edges.append((s, t, ci))
        else:
            w = net.node(); net.edges.append((s, w, ci)); gen(net, w, t, ci, depth - 1, rng, unequal)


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
    cin = {v: sum(E[e][2] for e in out[v]) for v in splits}
    q = [F(0)] * ne; tt = F(0); A = {v: out[v][0] for v in splits}; C = dict(A); up = []; last = {v: None for v in splits}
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
            if key(best)[:2] < key(A[v])[:2]:
                if last[v] is not None and tt - last[v] < D: ok = False                           # (4)
                A[v] = best; last[v] = tt; up.append((tt + D, v, best)); up.sort(key=lambda x: x[0])
            if sum(q[e] for e in out[v]) > len(out[v]) * cin[v] * D: ok = False               # (2)
        cand = [T] + ([up[0][0]] if up else [])
        for v in splits:
            a = A[v]
            for e in out[v]:
                if q[e] > 0 and rate[e] < 0: cand.append(tt - q[e] / rate[e])
                we, wa, re_, ra = q[e] / E[e][2], q[a] / E[a][2], rate[e] / E[e][2], rate[a] / E[a][2]
                if e != a and re_ < ra and we > wa: cand.append(tt + (we - wa) / (ra - re_))
        t1 = min(cand); hh = t1 - tt
        if tt >= 2 * T / 3: intQ += (2 * sum(q) + sum(rate) * hh) / 2 * hh
        q = [q[e] + rate[e] * hh for e in range(ne)]; tt = t1
    def lo_split(v):   # weighted deadline count: largest capacity first, ranks 1..k-1
        caps = sorted((E[e][2] for e in out[v]), reverse=True)[:-1]
        return sum((i + 1) * x for i, x in enumerate(caps)) * D
    lo = sum(lo_split(v) / c for v in splits)
    hi = sum(cin[v] / c * len(out[v]) * D for v in splits)
    return intQ / (T / 3) / c, lo, hi, ok, len(splits)


if __name__ == "__main__":
    rng = random.Random(19); runs = 0
    while runs < 50:
        unequal = runs >= 25
        net = Net(); s = net.node(); t = net.node(); c = F(rng.choice([6, 12, 36]))
        gen(net, s, t, c, 3, rng, unequal)
        if not any(sum(1 for e in net.edges if e[0] == v) >= 2 for v in range(net.n)): continue
        D = F(rng.randint(1, 4), rng.randint(1, 2))
        W, lo, hi, ok, ns = run(net, s, t, c, D, 300 * D)
        assert ok, 'invariant'
        assert lo - D / 20 <= W <= hi, (float(W / D), float(lo / D), float(hi / D))
        runs += 1
        print(ns, 'splits; W/Delta', round(float(W / D), 3), 'bounds', round(float(lo / D), 3), round(float(hi / D), 3))
    print('ok', runs, 'runs')
