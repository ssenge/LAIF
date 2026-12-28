"""Stationary density of p-toppling sandpiles on small multigraphs, floating point. A = multiplicities, s = sink edges, P[v][u] (u=n: sink) = probability per edge at v towards u."""
import itertools, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
from math import comb
def law(A, s, P, v):
    n = len(s); B = [(u, A[v][u]) for u in range(n) if A[v][u]] + ([(n, s[v])] if s[v] else [])
    out = {}
    for ks in itertools.product(*[range(k + 1) for _, k in B]):
        q = 1; c = [0] * n
        for (u, k), j in zip(B, ks):
            q *= comb(k, j) * P[v][u] ** j * (1 - P[v][u]) ** (k - j); c[v] -= j
            if u < n: c[u] += j
        if q: out[tuple(c)] = out.get(tuple(c), 0) + q
    return list(out.items())
def stat(A, s, P, everywhere=True):
    n = len(s); d = [sum(A[v]) + s[v] for v in range(n)]; L = [law(A, s, P, v) for v in range(n)]
    st = tuple(x - 1 for x in d); idx = {st: 0}; todo = [st]; R, C, V = [], [], []; S = sum(1 for x in s if x)
    add = [w for w in range(n) if s[w] or everywhere]   # at p = 1 additions only next to the sink can give a reducible chain
    while todo:
        h = todo.pop(); i = idx[h]; v = next((v for v in range(n) if h[v] >= d[v]), None)
        nx = [(tuple(x + (u == w) for u, x in enumerate(h)), 1 / len(add)) for w in add] if v is None else [(tuple(a + b for a, b in zip(h, c)), q) for c, q in L[v]]
        for g, q in nx:
            if g not in idx: idx[g] = len(idx); todo.append(g)
            R.append(idx[g]); C.append(i); V.append(q)
    N = len(idx); M = (sp.csc_matrix((V, (R, C)), shape=(N, N)) - sp.identity(N)).tocsc()
    x = np.concatenate([[1.0], sl.spsolve(M[1:, 1:], -M[1:, 0].toarray().ravel())]) if N > 1 else np.ones(1)
    r = {h: x[i] for h, i in idx.items() if all(a < b for a, b in zip(h, d))}; t = sum(r.values())
    return {h: w / t for h, w in r.items()}
def deficit(A, s, P):
    n = len(s)
    if not isinstance(P, list): P = [[P] * (n + 1)] * n
    D = sum(map(sum, A)) + sum(s)
    return D - n - sum(w * sum(h) for h, w in stat(A, s, P).items())
if __name__ == "__main__":
    PP = [.1, .3, .5, .7, .8, .9, .95, .99, .999, 1.0]
    for k in (2, 3, 5, 8, 12, 18):
        for s in ([1, 0], [1, 1], [k, 0], [k, k], [k, 1]):
            A = [[0, k], [k, 0]]; r = [deficit(A, s, p) for p in PP]
            print(k, s, np.round(r, 4), 'slope1 %.4f' % ((r[-1] - r[-2]) / .001), 'NONMONO' if any(a >= b for a, b in zip(r, r[1:])) else '', flush=True)
