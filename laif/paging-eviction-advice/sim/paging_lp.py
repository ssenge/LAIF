"""Exact finite-horizon LP game: randomized paging, k=2, 3 pages, one eviction-advice bit per request.
Request r in {0,1,2}, advice a in the two pages != r (page predicted to be requested later; ties allowed).
Algorithm: lazy, state = missing page m, behavioural flow over the history tree.
min c  s.t. cost(h) <= c*OPT(h) for every node h;  cost(h) <= cons*OPT(h) if all advice in h is valid for the sequence ending at h.
usage: pg2.py T cons   (cons = 1.0 for 1-consistent, 0 for no consistency constraint)"""
import sys, itertools
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
INF = 10**6
def valid(q, a):
    for t in range(len(q)):
        o = [p for p in range(3) if p != q[t]]
        def nxt(p):
            for s in range(t + 1, len(q)):
                if q[s] == p: return s
            return INF
        if nxt(a[t]) < nxt(o[0] if o[1] == a[t] else o[1]): return False
    return True
def main(T, cons, beta=0.0):
    nodes = [((), (), (INF, INF, 0))]   # seq, adv, dp (cost to be in state "missing m")
    par = [-1]; layer = [[0]]
    for d in range(T):
        nl = []
        for i in layer[-1]:
            q, a, dp = nodes[i]
            for r in range(3):
                for adv in [p for p in range(3) if p != r]:
                    nd = [INF] * 3
                    for m in range(3):
                        if m == r: continue
                        nd[m] = min(dp[m], dp[r] + 1)
                    nodes.append((q + (r,), a + (adv,), tuple(nd))); par.append(i); nl.append(len(nodes) - 1)
        layer.append(nl)
    N = len(nodes)
    # variables: f[i,m] 3N, g[i,e] 2N (only non-root), cost[i] N, c
    F = lambda i, m: 3 * i + m
    G = lambda i, k: 3 * N + 2 * i + k
    C = lambda i: 5 * N + i
    cv = 6 * N
    rows = []; cols = []; vals = []; beq = []; nr = 0
    def eq(terms, rhs):
        nonlocal nr
        for c_, v in terms: rows.append(nr); cols.append(c_); vals.append(v)
        beq.append(rhs); nr += 1
    eq([(F(0, 0), 1)], 0); eq([(F(0, 1), 1)], 0); eq([(F(0, 2), 1)], 1); eq([(C(0), 1)], 0)
    ub_rows = []; ub_cols = []; ub_vals = []; nu = 0
    bounds = [(0, None)] * (6 * N) + [(1, None)]
    for i in range(1, N):
        p = par[i]; r = nodes[i][0][-1]
        others = [m for m in range(3) if m != r]
        eq([(F(i, r), 1)], 0)
        for k, m in enumerate(others):
            eq([(F(i, m), 1), (F(p, m), -1), (G(i, k), -1)], 0)
        eq([(G(i, 0), 1), (G(i, 1), 1), (F(p, r), -1)], 0)
        eq([(C(i), 1), (C(p), -1), (F(p, r), -1)], 0)
    ubr = []; 
    for i in range(1, N):
        opt = min(nodes[i][2])
        ub_rows += [nu, nu]; ub_cols += [C(i), cv]; ub_vals += [1, -opt]; nu += 1
        if cons > 0 and valid(nodes[i][0], nodes[i][1]):
            ub_rows += [nu]; ub_cols += [C(i)]; ub_vals += [1]; ubr.append((nu, opt * cons + beta)); nu += 1
    b_ub = np.zeros(nu)
    for k, v in ubr: b_ub[k] = v
    Aeq = coo_matrix((vals, (rows, cols)), shape=(nr, cv + 1)).tocsr()
    Aub = coo_matrix((ub_vals, (ub_rows, ub_cols)), shape=(nu, cv + 1)).tocsr()
    c = np.zeros(cv + 1); c[cv] = 1
    res = linprog(c, A_ub=Aub, b_ub=b_ub, A_eq=Aeq, b_eq=np.array(beq), bounds=bounds, method="highs")
    print("T", T, "cons", cons, "beta", beta, "nodes", N, "status", res.status, "c", res.x[cv] if res.status == 0 else None, flush=True)
if __name__ == "__main__":
    main(int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]) if len(sys.argv) > 3 else 0.0)
