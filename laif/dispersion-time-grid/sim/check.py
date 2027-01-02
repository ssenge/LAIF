"""Checks for proofs/PROOFS.md: Green function increments (torus, grid), the identity for u, a small simulation."""
import math
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import spsolve

def chain(N, grid):
    """Symmetric chain P: torus walk, or grid walk with loops at the boundary."""
    I = np.arange(N * N); a, b = I // N, I % N
    P = sp.csr_matrix((N * N, N * N))
    for da, db in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        x, y = a + da, b + db
        if grid:
            out = (x < 0) | (x >= N) | (y < 0) | (y >= N)
            J = np.where(out, I, x * N + y)
        else:
            J = (x % N) * N + y % N
        P = P + sp.csr_matrix((np.full(N * N, .25), (I, J)), shape=P.shape)
    return P

def green(N, grid):
    """f with (I-P) f = n delta_o - 1, min f = 0, o = (0,0)."""
    n = N * N
    A = (sp.identity(n) - chain(N, grid)).tocsr()
    rhs = -np.ones(n); rhs[0] += n
    f = np.zeros(n)
    f[1:] = spsolve(A[1:, 1:].tocsc(), rhs[1:])     # f(o)=0, then shift
    assert abs(A @ f - rhs).max() < 1e-5
    return (f - f.min()).reshape(N, N)

def S(N):
    """S_N(N/8) of Lemma 1."""
    th = 2 * np.pi * np.arange(1, N) / N
    al = 2 * np.arcsinh(np.sin(th / 2))
    t = N / 8
    return float((N * np.sinh(al * t) / (2 * t * np.cosh(al / 2) * np.sinh(al * N / 2))).sum())

lim = 8 * sum(math.sinh(math.pi * j / 4) / math.sinh(math.pi * j) for j in range(1, 40))
assert lim < .6785
print("S_N(N/8):", [(N, round(S(N), 4)) for N in (16, 32, 64, 128, 256, 512)], "limit", round(lim, 4))
assert all(S(N) < .7 for N in range(32, 513))

for grid in (False, True):
    for N in (32, 33, 64, 101):
        f = green(N, grid)
        M = 2 * N if grid else N                          # side of the covering torus
        c = N - .5 if grid else N / 2                     # centre of the vacant region
        x = np.arange(N); x = x[x >= c] if not grid else x[::-1]
        y1 = (x - c) if not grid else (c - x)             # |y_1| along the ray from the centre
        if not grid:                                      # continue to the source row x = N = 0
            y1 = np.append(y1, N / 2); x = np.append(x, 0)
        E = np.diff(f[x, :], axis=0); t = y1[:-1] + .5
        assert E.min() > -1e-6                            # monotone
        s = t + (.5 if grid else 0) <= M / 8
        r = E[s] / t[s][:, None]
        assert 1.2 <= r.min() and r.max() <= 6.8, (grid, N, r.min(), r.max())
        # identity u = f - E f(X_tau) - k G_B(.,o), and positivity of u with G_B symmetric
        d = np.abs(np.arange(N) - c); D = np.maximum.outer(d, d).ravel()
        rho = N / 16; out = np.where(D > rho)[0]; B = np.where(D <= rho)[0]
        P = chain(N, grid); Q = P[out][:, out]; A = (sp.identity(len(out)) - Q).tocsc()
        o = int(np.where(out == 0)[0][0]); e = np.zeros(len(out)); e[o] = 1
        Go = spsolve(A, e); tau = spsolve(A, np.ones(len(out)))
        fr = f.ravel(); H = spsolve(A, P[out][:, B] @ fr[B]); k = 7
        assert np.allclose((N * N - k) * Go - tau, fr[out] - H - k * Go, rtol=1e-6, atol=1e-4)
        print("grid" if grid else "torus", N, "increments/t in [%.3f, %.3f]" % (r.min(), r.max()))

import numba as nb
@nb.njit
def idla(N, grid, seed):
    np.random.seed(seed)
    n = N * N; occ = np.zeros((N, N), nb.boolean); best = 0; order = np.zeros((n, 2), nb.int64)
    for i in range(n):
        a = b = 0; s = 0
        while occ[a, b]:
            q = np.random.randint(4)
            x = a + (q == 0) - (q == 1); y = b + (q == 2) - (q == 3)
            if grid:
                if x < 0 or x >= N or y < 0 or y >= N: continue     # jump chain of the looped walk
            else:
                x %= N; y %= N
            a, b = x, y; s += 1
        occ[a, b] = True; order[i, 0] = a; order[i, 1] = b; best = max(best, s)
    return best, order

for grid in (False, True):
    for N, reps in ((16, 200), (32, 100), (64, 40), (128, 8)):
        n = N * N; c = N - .5 if grid else N / 2; k = int(n ** .6); tot = []; rad = []
        for s in range(reps):
            b, order = idla(N, grid, s)
            assert len({(int(u), int(v)) for u, v in order}) == n
            tot.append(b); rad.append(np.abs(order[n - k:] - c).max())
        m = np.mean(tot); L = math.log(n)
        print("grid" if grid else "torus", N, "mean/(n log n) %.3f  mean/(n log^2 n) %.4f" % (m / n / L, m / n / L**2),
              "| last k=%d sites: max sup-distance to centre %.1f, sqrt(k)=%.1f" % (k, max(rad), k**.5))
print("all asserts passed")
