"""Numerical checks for gradient flow of L = |W_N ... W_1 - M|^2 / 2 with square layers."""
import numpy as np
from functools import reduce
from scipy.integrate import solve_ivp

rng = np.random.default_rng(0)

def prod(Ws, n):
    return reduce(lambda P, W: W @ P, Ws, np.eye(n))

def loss_grad(x, N, n, M):
    W = x.reshape(N, n, n)
    pre = [np.eye(n)]
    for A in W:
        pre.append(A @ pre[-1])
    E, suf, g = pre[-1] - M, np.eye(n), np.empty_like(W)
    for i in range(N - 1, -1, -1):
        g[i] = suf.T @ E @ pre[i].T
        suf = suf @ W[i]
    return (E ** 2).sum() / 2, g.ravel()

def hessian(x, N, n, M):
    """Exact Hessian: DF^T DF plus the second derivative of F paired with E."""
    W, k = x.reshape(N, n, n), n * n
    A = [prod(W[i + 1:], n) for i in range(N)]
    B = [prod(W[:i], n) for i in range(N)]
    E = prod(W, n) - M
    DF = np.concatenate([np.einsum('pa,bq->pqab', A[i], B[i]).reshape(k, k) for i in range(N)], 1)
    H = DF.T @ DF
    for i in range(N):
        for j in range(i):
            C, G = prod(W[j + 1:i], n), B[j] @ E.T @ A[i]      # tr(G V_i C V_j)
            block = np.einsum('da,bc->abcd', G, C).reshape(k, k)
            H[i * k:(i + 1) * k, j * k:(j + 1) * k] += block
            H[j * k:(j + 1) * k, i * k:(i + 1) * k] += block.T
    return H, (DF ** 2).sum()

def check_hessian():
    worst = 0
    for N, n in [(3, 2), (5, 2), (5, 3), (7, 2)]:
        x, M, s = rng.normal(size=N * n * n), rng.normal(size=(n, n)), 1e-5
        H, tr = hessian(x, N, n, M)
        fd = np.array([(loss_grad(x + s * e, N, n, M)[1] - loss_grad(x - s * e, N, n, M)[1]) / (2 * s)
                       for e in np.eye(x.size)])
        worst = max(worst, abs(H - fd).max() / abs(H).max(), abs(np.trace(H) - tr) / tr)
    assert worst < 1e-6, worst
    print(f"Hessian formula and Laplacian identity: relative error {worst:.1e}")

def flat_points(N, n):
    """Points with product zero, vanishing gradient and vanishing Hessian."""
    if N >= 3:
        for _ in range(3):
            W = rng.normal(size=(N, n, n))
            W[rng.choice(N, 3, replace=False)] = 0
            yield W
    if N == 7 and n == 2:                                       # three zero products, no zero layer
        a, b, I = np.diag([1., 0]), np.array([[0, 1.], [0, 0]]), np.eye(2)
        yield np.array([b, a, I, b, a, b, a])
        yield np.array([b, a, b, a, I, b, a])

def check_trace_bound():
    """Laplacian <= C |Hessian|^2 near flat points: the ratio stays bounded as the distance shrinks."""
    for N, n in [(5, 2), (6, 2), (7, 2), (8, 2), (5, 3), (6, 3)]:
        big = {1e-1: 0, 1e-2: 0, 1e-3: 0}
        for W in flat_points(N, n):
            M = np.eye(n)
            assert np.linalg.norm(hessian(W.ravel(), N, n, M)[0]) < 1e-12
            for s in big:
                for _ in range(40):
                    d = rng.normal(size=W.size) * (rng.random(W.size) < rng.choice([.1, .3, 1]))
                    H, tr = hessian(W.ravel() + s * d, N, n, M)
                    if (h := np.linalg.norm(H, 2)) > 1e-14:
                        big[s] = max(big[s], tr / h ** 2)
        assert big[1e-3] < 100 and big[1e-3] < 20 * (big[1e-2] + 1), (N, n, big)
        print(f"N={N} n={n}: max Laplacian / |Hessian|^2 at distances 1e-1, 1e-2, 1e-3:",
              *(f"{v:.2f}" for v in big.values()))

def flow(x, N, n, M, T=1e6):
    done = lambda t, y: loss_grad(y, N, n, M)[0] - 1e-10
    done.terminal = True
    s = solve_ivp(lambda t, y: -loss_grad(y, N, n, M)[1], (0, T), x, method='LSODA', rtol=1e-9, atol=1e-11, events=done)
    return loss_grad(s.y[:, -1], N, n, M)[0]

def check_flows():
    for N in (3, 5, 7):
        n, M = 2, np.array([[1., .3], [-.2, .8]])
        end = [flow(rng.normal(size=N * 4) * .8, N, n, M) for _ in range(8)]
        end += [flow(W.ravel() + .1 * rng.normal(size=N * 4), N, n, M) for W in flat_points(N, n)]
        print(f"N={N} n=2: {sum(e < 1e-9 for e in end)} of {len(end)} flows reach loss below 1e-9, largest final loss {max(end):.1e}")
        assert max(end) < 1e-9

if __name__ == "__main__":
    check_hessian(); check_trace_bound(); check_flows()
