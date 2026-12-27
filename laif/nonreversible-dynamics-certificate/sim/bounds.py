"""Theorems 2, 5 and 6 on random whitened encoders with parts of degree 1 and 2, n = m = 2 (exact covariances)."""
import numpy as np
g = np.random.default_rng(1); q = 2**.5
def T2(A):                                    # T on (z1^2-1)/sqrt2, z1 z2, (z2^2-1)/sqrt2
    a, b, c, d = A.ravel()
    return np.array([[a*a, q*a*b, b*b], [q*a*c, a*d + b*c, q*b*d], [c*c, q*c*d, d*d]])   # rows: image coefficients
def power(M, k): return np.linalg.matrix_power(M, k)
cnt = [0, 0, 0]
for _ in range(60000):
    A = g.normal(size=(2, 2)); A *= g.uniform(.2, .95) / np.linalg.norm(A, 2)
    if abs(np.linalg.det(A)) < 1e-3: continue
    X = g.normal(size=(2, 5)) * np.r_[1, 1, np.full(3, 10**g.uniform(-2, .5))]
    X = np.linalg.solve(np.linalg.cholesky(X @ X.T), X); Y, Z = X[:, :2], X[:, 2:]          # whitened h = Y z + Z q2
    S = np.block([[A, np.zeros((2, 3))], [np.zeros((3, 2)), T2(A)]])                       # T acts on coefficients from the right
    C = lambda k: X @ power(S, k) @ X.T
    dist = 2 * (2 - np.linalg.svd(Y)[1].sum()); al1 = np.linalg.norm(A, 2)**2
    R = X @ S - C(1) @ X; s = np.linalg.svd(C(1))[1][-1]
    if s > al1: assert dist <= 2 * (R**2).sum() / (s - al1)**2 + 1e-9; cnt[0] += 1
    L = int(g.integers(1, 5)); M = power(A, L); al = np.linalg.norm(M, 2)**2; sv = np.linalg.svd(M)[1]
    if sv[-1] > al:
        assert (C(L)**2).sum() <= (M**2).sum() + 1e-12 and abs(np.linalg.det(C(L))) <= abs(np.linalg.det(M)) + 1e-12; cnt[1] += 1
    mu = np.abs(np.linalg.eigvals(C(L))); l = np.abs(np.linalg.eigvals(M)).min()
    if min(mu.min(), l) < 1e-9: continue
    F = np.poly1d([1.])
    for v in (l, l, *mu): F *= np.poly1d([1 / v, 1])
    if F(al) < 2:
        H = [np.trace(C(j * L)) - np.trace(power(C(L), j)) for j in range(5)]
        assert dist <= 2 * sum(F.c[::-1][j] * abs(H[j]) for j in range(2, 5)) / (2 - F(al)) + 1e-9; cnt[2] += 1
print("cases tested for Theorems 2, 5, 6:", cnt); assert min(cnt) > 100
