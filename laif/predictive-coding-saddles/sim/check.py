"""Equilibrated predictive coding energy of deep linear networks: numerical checks of the theorems."""
import numpy as np
rng = np.random.default_rng(0)


def F(Ws, X, Y):
    """F = 1/2 tr D^T S^-1 D with S = I + sum_l B_l B_l^T, B_l = W_L ... W_(l+1)."""
    S, B = np.eye(Y.shape[0]), np.eye(Y.shape[0])
    for W in Ws[:0:-1]:
        B = B @ W
        S = S + B @ B.T
    D = Y - B @ Ws[0] @ X
    return .5 * np.sum(D * np.linalg.solve(S, D))


def F_direct(Ws, X, Y):
    """The same by least squares over the activities."""
    L, N = len(Ws), X.shape[1]
    dims = [W.shape[0] for W in Ws[:-1]]
    off = np.r_[0, np.cumsum(dims)]
    rows, rhs = [], []
    for l, W in enumerate(Ws):
        J = np.zeros((W.shape[0], off[-1])); c = np.zeros((W.shape[0], N))
        if l < L - 1: J[:, off[l]:off[l + 1]] = np.eye(W.shape[0])
        else: c = c - Y
        if l > 0: J[:, off[l - 1]:off[l]] -= W
        else: c = c + W @ X
        rows.append(J); rhs.append(c)
    J, c = np.vstack(rows), np.vstack(rhs)
    return .5 * np.sum((J @ np.linalg.lstsq(J, c, rcond=None)[0] - c) ** 2)


def derivs(Ws, X, Y, h=1e-3):
    """Gradient and Hessian by central differences of fourth order."""
    sh = [W.shape for W in Ws]; cut = np.cumsum([a * b for a, b in sh])[:-1]
    x0 = np.concatenate([W.ravel() for W in Ws]); n = len(x0)
    f = lambda x: F([p.reshape(s) for p, s in zip(np.split(x, cut), sh)], X, Y)
    I, c = np.eye(n) * h, [(1, 8 / 12), (-1, -8 / 12), (2, -1 / 12), (-2, 1 / 12)]
    g = np.array([sum(w * f(x0 + a * I[i]) for a, w in c) for i in range(n)]) / h
    H = np.array([[sum(w * v * f(x0 + a * I[i] + b * I[j]) for a, w in c for b, v in c) for j in range(n)]
                  for i in range(n)]) / h ** 2
    return g, H


def orth(n):
    return np.linalg.qr(rng.normal(size=(n, n)))[0]


def critical(X, Y, S, widths, scale):
    """Critical point with row space S (orthonormal columns, S in the row space of X), Lemma 3."""
    k, C = S.shape[1], rng.normal(size=(S.shape[1],) * 2)
    Ws, n0 = [], X.shape[0]
    first = orth(widths[0])[:, :k] @ C                         # W_1 X = first S^T
    Ws.append(scale * first @ S.T @ np.linalg.pinv(X))
    for a, b in zip(widths, widths[1:]):
        Ws.append(rng.normal(size=(b, a)) * .8)
    Z = X
    for W in Ws: Z = W @ Z
    assert np.linalg.matrix_rank(Z, tol=1e-8) == k == widths[-1]
    return Ws + [Y @ np.linalg.pinv(Z)], Z


def smallest_M(Ws, Z, X, Y, S):
    N = X.shape[1]; A = Y.T @ Y
    Sp = np.linalg.svd(S.T)[2][S.shape[1]:].T                  # basis of the complement of S
    PTp = np.eye(N) - np.linalg.pinv(X) @ X
    k = S.shape[1]; K, B = np.eye(k), np.eye(k)
    for W in Ws[-2:0:-1]:
        B = B @ W; K = K + B @ B.T
    G = S.T @ Z.T @ np.linalg.solve(K, Z @ S)
    M = (np.kron(S.T @ A @ S, np.eye(N - k)) + np.kron(G, Sp.T @ PTp @ Sp) - np.kron(np.eye(k), Sp.T @ A @ Sp))
    return np.linalg.eigvalsh(M)[0]


if __name__ == "__main__":
    for _ in range(50):                                        # closed form of F
        d = rng.integers(1, 4, size=rng.integers(3, 6)); N = rng.integers(1, 5)
        Ws = [rng.normal(size=(b, a)) for a, b in zip(d, d[1:])]
        X, Y = rng.normal(size=(d[0], N)), rng.normal(size=(d[-1], N))
        assert abs(F(Ws, X, Y) - F_direct(Ws, X, Y)) < 1e-9

    neg = pos = 0                                              # Theorem 5: sign of the Hessian = sign of M
    while neg < 60 or pos < 60:
        N, r = 4, int(rng.integers(1, 4)); k = int(rng.integers(1, r + 1)); L = int(rng.integers(2, 5))
        V, s = orth(N), rng.uniform(.3, 2, size=N)
        Y = np.diag(s) @ V.T
        idx = rng.permutation(N)
        S = V[:, idx[:k]]                                      # invariant, inside T
        T = np.hstack([S, (V[:, idx[k:]] @ orth(N - k))[:, :r - k]])   # T is S plus a random part
        X = rng.normal(size=(r, r)) @ T.T
        widths = [int(rng.integers(k, 4)) if k < 3 else 3 for _ in range(L - 2)] + [k]
        Ws, Z = critical(X, Y, S, widths, rng.uniform(.3, 4))
        m = smallest_M(Ws, Z, X, Y, S)
        if abs(m) < .05 or (m < 0 and neg >= 60) or (m > 0 and pos >= 60): continue
        if max(np.abs(W).max() for W in Ws) > 8: continue
        g, H = derivs(Ws, X, Y); e = np.linalg.eigvalsh(H)[0]
        assert np.abs(g).max() < 1e-6, np.abs(g).max()
        assert (e < -1e-5) if m < 0 else (e > -1e-5), (m, e)
        neg += m < 0; pos += m > 0
    print("Theorem 5:", neg, "critical points with a negative and", pos, "without a negative direction, all as predicted")

    cnt = 0                                                    # Theorem 7(a): Y = C X, every non-leading S is strict
    while cnt < 60:
        N, r = 5, 3; k = int(rng.integers(1, 3)); L = int(rng.integers(2, 5))
        X = rng.normal(size=(r, N)); Y = rng.normal(size=(3, r)) @ X
        V = np.linalg.svd(Y)[2].T; idx = rng.permutation(3)[:k]
        if set(idx) == set(range(k)): continue
        Ws, Z = critical(X, Y, V[:, idx], [3] * (L - 2) + [k], rng.uniform(.3, 2))
        if max(np.abs(W).max() for W in Ws) > 8: continue
        g, H = derivs(Ws, X, Y); assert np.abs(g).max() < 1e-5 and np.linalg.eigvalsh(H)[0] < -1e-5
        cnt += 1
    print("Theorem 7(a):", cnt, "critical points that are not minima, all strict saddles")

    X, Y = np.array([[1., 0]]), np.array([[0., 1]])            # Example 9(a)
    for m, sign in ((0, -1), (.9, -1), (1, 0), (1.1, 0)):
        g, H = derivs([np.array([[m]]), np.zeros((1, 1))], X, Y); e = np.linalg.eigvalsh(H)[0]
        assert np.abs(g).max() < 1e-8 and (e < -1e-2 if sign else e > -1e-6)
    a, b = rng.normal(size=2); assert abs(F([np.array([[a]]), np.array([[b]])], X, Y) - .5 * (1 + a*a*b*b) / (1 + b*b)) < 1e-12
    assert F([np.array([[.99]]), np.array([[.05]])], X, Y) < .5
    X, Y = np.array([[1., 0]]), np.diag([1., 2])               # Example 9(b)
    for m2 in (1, 2, 3, 4, 9):
        m = m2 ** .5; Ws = [np.array([[m]]), np.array([[1 / m], [0]])]
        g, H = derivs(Ws, X, Y)
        print("Example 9: m^2 =", m2, "F =", round(F(Ws, X, Y), 6), "eigenvalues", np.round(np.linalg.eigvalsh(H), 5) + 0.)
        assert np.abs(g).max() < 1e-8
    m = 3 ** .5
    low = min(F([np.array([[m - .01]]), np.array([[1 / (m - .01)], [b]])], X, Y) for b in np.linspace(-.3, .3, 601))
    assert low < 2 - 1e-9
    print("near m^2 = 3 there are values below 2: 2 -", 2 - low)
    t = 1e-4; print("infimum 1/2 approached:", F([np.array([[0.]]), np.array([[0], [1 / t]])], X, Y))

    s15 = 15 ** .5 / 4                                         # Example 10, a deeper example, and a tie
    X = np.array([[1, 0, 0], [0, .25, s15]]); Y = np.array([[1., 0, 0], [0, 2, 0]])
    for m, sign in ((1.8, -1), (2, 0), (2.2, 0)):
        g, H = derivs([np.array([[m, 0]]), np.array([[1 / m], [0]])], X, Y); e = np.linalg.eigvalsh(H)[0]
        assert np.abs(g).max() < 1e-8 and (e < -1e-3 if sign else e > -1e-6); print("Example 10: m =", m, "smallest", round(e, 5) + 0.)
    X, Y = np.array([[1., 0]]), np.diag([1., 2])
    for m2, sign in ((5, -1), (6, 0), (7, 0)):
        g, H = derivs([np.array([[m2 ** .5]]), np.eye(1), np.array([[m2 ** -.5], [0]])], X, Y); e = np.linalg.eigvalsh(H)[0]
        assert np.abs(g).max() < 1e-8 and (e < -1e-3 if sign else e > -1e-6)
    X, Y = np.eye(3)[:2], np.diag([1., 1, 2])                  # tie: S = first axis, D = second axis
    for m2, sign in ((2.5, -1), (3, 0), (4, 0)):
        g, H = derivs([np.array([[m2 ** .5, 0]]), np.array([[m2 ** -.5], [0], [0]])], X, Y); e = np.linalg.eigvalsh(H)
        assert np.abs(g).max() < 1e-8 and (e[0] < -1e-3 if sign else e[0] > -1e-6)
        if m2 == 4: assert np.sum(np.abs(e) < 1e-6) == 2       # dimension of C: scale m and rotation of S inside T
    X, Y = np.array([[1., 0, 0], [0, .6, .8]]), None           # a maximizer that is no eigenvector: always strict
    A = np.diag([1., 0, 0]); d, w = X[1], np.array([0, -.8, .6]); A += np.outer(d, d) + .5 * (np.outer(d, w) + np.outer(w, d)) + np.outer(w, w)
    Y = np.linalg.cholesky(A).T
    for m in (.5, 1, 3, 10):
        g, H = derivs([np.array([[m, 0]]), Y[:, :1] / m], X, Y)
        assert np.abs(g).max() < 1e-7 and np.linalg.eigvalsh(H)[0] < -1e-6
    print("Theorem 8: ties as predicted")
