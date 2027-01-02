"""Exact checks for Theorem 4 (i) on small graphs: the action of the generator on chi_A = 1{no infected vertex in A},
the bound (2c)^k k! for its powers, and the bound |u^(k)(t)| <= 2 (2c)^k k! on the derivatives behind the analytic continuation."""
import math
import numpy as np
from scipy.linalg import expm, null_space
from curvature import generator

GRAPHS = {'C5': (5, [(i, (i + 1) % 5) for i in range(5)]), 'star6': (6, [(0, i) for i in range(1, 6)]),
          'C7': (7, [(i, (i + 1) % 7) for i in range(7)]), 'K4': (4, [(i, j) for i in range(4) for j in range(i)])}


def run(n, edges, a, k, lam):
    N = 1 << n
    L = generator(n, edges, a, k, lam)
    nb = [[] for _ in range(n)]
    for u, v in edges:
        nb[u].append(v); nb[v].append(u)
    c = a + k + lam * max(map(len, nb))
    chi = np.array([[float(x & A == 0) for x in range(N)] for A in range(N)])
    M = np.zeros((N, N))                      # L chi_A = sum_B M[A,B] chi_B
    for A in range(N):
        for v in range(n):
            if A >> v & 1:
                M[A, A ^ (1 << v)] += k
                M[A, A] -= k + a + lam * len(nb[v])
                for w in nb[v]:
                    M[A, A | 1 << w] += lam
    assert np.abs(chi @ L.T - M @ chi).max() < 1e-9
    size = np.array([bin(A).count('1') for A in range(N)])
    assert (np.abs(M).sum(1) <= 2 * c * size + 1e-9).all()
    mu = np.abs(null_space(L.T)[:, 0]); mu /= mu.sum()
    worst = 0.0
    for t in (0.0, 0.5, 2.0):
        g, row = expm(t * L) @ chi[1], np.eye(N)[1]
        for j in range(1, 9):
            row, g = row @ M, L @ g
            bound = (2 * c) ** j * math.factorial(j)
            assert np.abs(row).sum() <= bound * (1 + 1e-9)
            worst = max(worst, np.abs(g).max() / (2 * bound))
    assert worst <= 1
    bias = np.abs(chi @ np.eye(N) - (chi @ mu)[:, None])[[1 << v for v in range(n)]].min()
    assert bias >= min(a, k) / c - 1e-9       # the bias of one vertex at time 0, from every start
    return worst, bias * c / min(a, k)


if __name__ == '__main__':
    for name, (n, e) in GRAPHS.items():
        for p in ((1.0, 1.0, 0.3), (0.2, 1.0, 2.0), (0.1, 0.5, 3.0), (1.0, 0.2, 1.0)):
            print(name, p, 'derivative/bound %.3f  bias/bound %.2f' % run(n, e, *p))
    print('ALL OK')
