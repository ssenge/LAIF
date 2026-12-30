"""Theorems 6 and 7 and Proposition 8 on random linear systems: exact linear algebra, with asserts."""
import numpy as np
mp = np.linalg.matrix_power; r = np.random.default_rng(1)
def parts(F, A, B, H, S0, W=0.):
    n, m = B.shape; C = np.hstack([mp(A, H-1-k) @ B for k in range(H)])
    R = S0 - S0 @ F.T @ np.linalg.solve(F @ S0 @ F.T, F @ S0)
    N = F @ (mp(A, H) @ R @ mp(A, H).T + W * sum(mp(A, k) @ mp(A, k).T for k in range(H))) @ F.T
    G = F @ C; e = m*H - np.trace(G.T @ np.linalg.solve(G @ G.T + N, G))
    return np.trace(F @ A @ R @ A.T @ F.T) + W*np.trace(F @ F.T), e, C
strict = 1e9
for _ in range(1000):
    n = r.integers(2, 6); m = r.integers(1, 3); H = n + r.integers(0, 2); d = r.integers(1, n)
    lam = np.linspace(.4, 1.6, n) * r.choice([-1, 1], n); V = np.linalg.qr(r.normal(size=(n, n)))[0] + .2*r.normal(size=(n, n))
    A = V @ np.diag(lam) @ np.linalg.inv(V); B = r.normal(size=(n, m)); Q = r.normal(size=(n, n)); S0 = Q @ Q.T + .1*np.eye(n)
    C = parts(np.eye(n)[:1], A, B, H, S0)[2]
    if np.linalg.cond(C) > 1e4: continue
    L = np.linalg.inv(V)                                   # rows: left eigenvectors
    for idx in (np.argsort(abs(lam))[:d], np.argsort(-abs(lam))[:d]):   # most stable, most unstable
        p, e, _ = parts(r.normal(size=(d, d)) @ L[idx], A, B, H, S0)
        assert abs(e - (m*H - d)) < 1e-5 and p < 1e-6, (p, e, m*H - d)
    p, e, _ = parts(np.linalg.qr(r.normal(size=(n, d)))[0].T, A, B, H, S0)
    assert e >= m*H - d - 1e-6; strict = min(strict, p)
print("Theorems 6 and 7 hold; smallest prediction loss of a random (non-invariant) encoder:", strict); assert strict > 0
for al in (.5, 1.5):
    for b in (.5, 2.):
        e = parts(np.array([[1., 0]]), np.diag([al, .7]), np.diag([b, 1.]), 6, np.eye(2), .1)[1]
        assert abs(e - (12 - b*b/(b*b + .1))) < 1e-9
print("Proposition 8 holds")
