"""Firing sets for a stimulus chosen in dependence on the graph: random graph, and the cycle of blocks of Theorem 2."""
import numpy as np
n, k, p, T = 4000, 100, .1, 60; r = np.random.default_rng(1); m = round(1/p); g = np.arange(n)//(n//m)
G = (r.random((n, n)) < p).astype(float); B = ((g[None, :]-g[:, None]) % m == 1).astype(float)
def run(E, A, beta):
    X = np.full(n, p*k-1); X[A] = p*k; W = E.copy(); first = set(A.tolist()); seen = set(first); last = 1; prev = None
    for t in range(1, T):
        X[A] *= 1+beta
        if prev is not None: W[np.ix_(prev, A)] *= 1+beta
        prev, A = A, np.lexsort((r.random(n), -(X+W[A].sum(0))))[:k]
        if set(A.tolist())-seen: last = t+1; seen |= set(A.tolist())
    return len(first & set(A.tolist()))/k, len(seen)/k, last
for name, E, A in (('random graph', G, np.flatnonzero(G[:, 0])[:k]), ('cycle of blocks', B, np.arange(k))):
    for beta in (.4, .7, 1.): a, b, c = run(E, A, beta); print(f'| {name} | {beta} | {a:.2f} | {b:.2f} | {c} |', flush=True)
