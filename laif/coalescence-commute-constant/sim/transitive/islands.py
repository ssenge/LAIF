"""Checks of ISLANDS.md in floating point (numpy, scipy): Theorem 3 on random cyclic networks, and the slope of
K - EC in ln n for b complete islands of m states. The proofs do not depend on this program."""
import itertools

import numpy as np
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import spsolve


def constants(p):
    """R, rho and I for the symmetric rate matrix p of a vertex-transitive network (p[x,x] = 0)."""
    m = len(p)
    L = p - np.diag(p.sum(1))
    G = np.linalg.inv(np.eye(m) - L)
    R = 1 / G[0, 0]
    r = R * G
    E = np.eye(m)
    H = 3 * np.eye(m**3) - np.kron(np.kron(L, E), E) - np.kron(np.kron(E, L), E) - np.kron(np.kron(E, E), L)
    rhs = np.zeros(m**3)
    for y, z, w in itertools.product(range(m), repeat=3):
        if y == z or z == w or y == w:
            i = (y * m + z) * m + w
            H[i] = 0
            H[i, i] = 1
            rhs[i] = r[y, w] if y == z else r[y, z]
    r3 = np.linalg.solve(H, rhs).reshape(m, m, m)[0]
    rho = (r[0]**2).sum()
    left = ((1 - r[0])[:, None] * r3).sum()
    return R, rho, 2 * R * (R - rho) - left


def difference(m, b, p):
    """K - EC for b islands of m states: rate p + 1/n inside, 1/n across; chain of the occupancies of the cluster."""
    n = m * b
    states = [c for c in itertools.product(range(b + 1), repeat=m) if sum(c) <= b]      # c[i-1] islands with i states
    index = {c: i for i, c in enumerate(states)}
    size = lambda c: sum((i + 1) * v for i, v in enumerate(c))
    M = lil_matrix((len(states), len(states)))
    f = np.zeros(len(states))
    for c, row in index.items():
        k = size(c)
        if k in (0, n):
            M[row, row] = 1
            continue
        f[row] = k * (n - 2 * k) / n
        for i, number in enumerate((b - sum(c),) + c):
            for step, rate in ((1, (m - i) * (k / n + p * i)), (-1, i * ((n - k) / n + p * (m - i)))):
                if number and rate:
                    new = list(c)
                    if i:
                        new[i - 1] -= 1
                    if i + step:
                        new[i + step - 1] += 1
                    M[row, row] += number * rate
                    M[row, index[tuple(new)]] -= number * rate
    return spsolve(M.tocsr(), f)[index[(1,) + (0,) * (m - 1)]]


rng = np.random.default_rng(1)
smallest = np.inf
for _ in range(400):
    m = int(rng.integers(2, 8))
    q = np.zeros(m)
    for d in range(1, m // 2 + 1):
        q[d] = q[-d % m] = 10 ** rng.uniform(-3, 3)
    R, rho, I = constants(np.array([[q[(y - x) % m] for y in range(m)] for x in range(m)]))
    assert I > 0
    smallest = min(smallest, I / (2 * R * (R - rho)))
print("Theorem 3 holds on 400 random cyclic networks; smallest relative gap %.2e" % smallest)
for m, p, sizes in ((2, 1.0, (20, 40, 80)), (3, 3.0, (8, 16, 32))):
    R, rho, I = constants(p * (np.ones((m, m)) - np.eye(m)))
    D = [difference(m, b, p) for b in sizes]
    slopes = [(D[i + 1] - D[i]) / np.log(sizes[i + 1] / sizes[i]) for i in range(len(D) - 1)]
    print("m = %d, p = %g: slopes %s, limit %.4f" % (m, p, " ".join("%.4f" % s for s in slopes), I / (2 * R**2)))
