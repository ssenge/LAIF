"""Lemma 3 and Theorems 6 and 7 (single coordinates, h = 0): bounds along runs of both cyclic methods."""
import numpy as np
from math import ceil, log2, sqrt
rng = np.random.default_rng(1)

def triangle(K):  # skew matrix of norm at most 1 whose triangular part is large
    i = np.arange(K); H = np.subtract.outer(i, i).astype(float); np.fill_diagonal(H, 1)
    H = 1/H; np.fill_diagonal(H, 0); return H/np.linalg.norm(H, 2)

def psd(K, low=0.0):
    Q, _ = np.linalg.qr(rng.normal(size=(K, K))); e = rng.uniform(low, 1, K); e[0] = 1
    return Q @ np.diag(e) @ Q.T

def huber_map(K):  # gradient of a convex function that is not quadratic, 1-Lipschitz
    B = rng.normal(size=(2*K, K)); B /= np.linalg.norm(B, 2); c = rng.normal(size=2*K)*.3
    f = lambda x: np.sum(np.where(abs(B@x-c) < .2, (B@x-c)**2/2, .2*abs(B@x-c)-.02))
    return f, lambda x: B.T @ np.clip(B@x - c, -.2, .2)

def dual_averaging(F, K, x0, r, us):  # method of Theorem 6, L = 1
    Lh = ceil(log2(K+1)); a = 1/(2*Lh); x = x0.copy(); z = np.zeros(K); e = np.zeros(K); S = np.zeros(K); worst = 0
    for i in range(1, r+1):
        old = x.copy(); p = np.zeros(K)
        for k in range(K):
            p[k] = F(x)[k]; z[k] += a*(p[k] + e[k]); x[k] = x0[k] - z[k]
        e = F(x) - p
        assert np.linalg.norm(e) <= Lh*np.linalg.norm(x-old) + 1e-12
        S += x; av = S/i
        for u in us:
            lhs = i*a*(F(u) @ (av-u)) + np.sum((u-x)**2)/4; rhs = np.sum((u-x0)**2)/2
            assert lhs <= rhs + 1e-9; worst = max(worst, lhs/rhs)
    return worst

def accelerated(f, G, K, x0, xs, r):  # method of Theorem 7, M = 1
    LA = sqrt(2)*ceil(log2(K)); A = 0.; aold = 0.; y = x0.copy(); v = x0.copy(); z = np.zeros(K); e = np.zeros(K); worst = 0
    for i in range(1, r+1):
        q = 2/(5*LA); a = (q + sqrt(q*q + 4*q*A))/2; An = A + a
        x = (A*y + a*v)/An; w = x.copy(); p = np.zeros(K); yn = y.copy(); vn = v.copy()
        for k in reversed(range(K)):
            p[k] = G(w)[k]; z[k] += a*(p[k] + aold/a*e[k]); vn[k] = x0[k] - z[k]; yn[k] = (A*y[k] + a*vn[k])/An; w[k] = yn[k]
        e = G(x) - p; y, v, A, aold = yn, vn, An, a
        assert np.linalg.norm(e) <= ceil(log2(K))*np.linalg.norm(y-x) + 1e-12
        gap = f(y) - f(xs); bound = 5*LA*np.sum((x0-xs)**2)/i**2
        assert gap <= bound + 1e-9 and A >= i*i/(10*LA) - 1e-12; worst = max(worst, gap/bound)
    return worst

for K in (2, 3, 8, 33, 100):
    w6 = []; w7 = []
    for M in (triangle(K), .5*triangle(K) + .5*psd(K)):
        F = lambda x, M=M: M @ x
        w6.append(dual_averaging(F, K, rng.normal(size=K), 60, [np.zeros(K)] + [rng.normal(size=K) for _ in range(4)]))
    f, G = huber_map(K); x = np.zeros(K)
    for _ in range(4000): x = x - G(x)
    w6.append(dual_averaging(G, K, rng.normal(size=K), 60, [x]))
    w7.append(accelerated(f, G, K, rng.normal(size=K), x, 150))
    A = psd(K); w7.append(accelerated(lambda x: x @ A @ x/2, lambda x: A @ x, K, rng.normal(size=K), np.zeros(K), 150))
    print(f"K={K}: largest ratio to the bound: Theorem 6 {max(w6):.3f}, Theorem 7 {max(w7):.3f}")
print("all checks passed")
