"""Bakry-Emery curvature of the noisy SIS epidemic on small graphs: the largest r with Gamma_2(f) >= r*Gamma(f) at every state."""
import numpy as np
from scipy.linalg import eigh


def generator(n, edges, a, k, lam):
    N = 1 << n
    L = np.zeros((N, N))
    nb = [[] for _ in range(n)]
    for u, v in edges:
        nb[u].append(v); nb[v].append(u)
    for x in range(N):
        for v in range(n):
            r = k if x >> v & 1 else a + lam * sum(x >> w & 1 for w in nb[v])
            L[x, x ^ (1 << v)] += r
            L[x, x] -= r
    return L


def gamma(L, x):
    """Matrix of 2*Gamma(f)(x) = sum_y L(x,y)(f(y)-f(x))^2."""
    G = np.diag(np.where(np.arange(len(L)) == x, 0.0, L[x]))
    row = L[x].copy(); row[x] = 0
    G[x] -= row; G[:, x] -= row; G[x, x] += row.sum()
    return G


def curvature(L):
    N = len(L)
    gs = [gamma(L, x) for x in range(N)]
    best = np.inf
    for x in range(N):
        near = np.nonzero(L[x])[0]
        G = gs[x]
        G2 = 0.5 * (sum(L[x, y] * gs[y] for y in near) - G @ L - L.T @ G)
        A = [y for y in near if y != x]
        B = [y for y in np.nonzero((L[near] != 0).any(axis=0))[0] if y != x and y not in A]
        # f(x) = 0; minimize over the values at distance 2
        S = G2[np.ix_(A, A)] - G2[np.ix_(A, B)] @ np.linalg.pinv(G2[np.ix_(B, B)]) @ G2[np.ix_(B, A)]
        best = min(best, eigh((S + S.T) / 2, G[np.ix_(A, A)], eigvals_only=True)[0])
    return best


if __name__ == '__main__':
    one = curvature(generator(1, [], 0.5, 1.0, 0.0))
    assert abs(one - min(3 * 0.5 + 1, 3 * 1 + 0.5) / 2) < 1e-9   # single vertex, by hand
    graphs = {'C4': (4, [(i, (i + 1) % 4) for i in range(4)]), 'C6': (6, [(i, (i + 1) % 6) for i in range(6)]),
              'K33': (6, [(i, j) for i in range(3) for j in range(3, 6)])}
    for a, k in ((1.0, 1.0), (0.2, 1.0)):
        for name, (n, e) in graphs.items():
            print(name, 'a', a, 'kappa', k, ' '.join('lam %.2f: %.3f' % (l, curvature(generator(n, e, a, k, l))) for l in (0.01, 0.1, 0.3, 1, 3)))
