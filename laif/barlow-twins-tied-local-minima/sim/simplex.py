"""Theorem 4: a regular simplex is a local minimum although its span is not invariant under M (0 < beta < 1)."""
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(0)
def loss(B, M, beta, K):
    W = B.reshape(K, K); W = W / np.linalg.norm(W, axis=0)
    C = W.T @ M @ W; c = np.diag(C)
    return ((1 - c)**2).sum() + beta * ((C**2).sum() - (c**2).sum())

def second_order(M, W, beta):
    K = W.shape[1]; C = W.T @ M @ W; c = np.diag(C)
    F = -beta * C; F[np.diag_indices(K)] = 1 - c
    L = (1 - c) * c - beta * ((C**2).sum(0) - c**2)
    assert np.linalg.norm(M @ W @ F - W * L) < 1e-12 and np.abs(L).max() < 1e-12
    basis = []
    for k in range(K):
        for v in np.linalg.svd(W[:, [k]])[0][:, 1:].T:
            H = np.zeros((K, K)); H[:, k] = v; basis.append(H)
    w = np.sqrt(beta) * np.ones((K, K)); w[np.diag_indices(K)] = 1
    D = np.array([(w * (H.T @ M @ W + W.T @ M @ H)).ravel() for H in basis])
    return D @ D.T - 2 * np.array([[np.sum(F * (G.T @ M @ H)) for H in basis] for G in basis])

for K in range(2, 7):
    U = np.linalg.eigh(np.eye(K) - 1 / K)[1][:, 1:].T
    W = np.vstack([U / np.linalg.norm(U, axis=0), np.zeros(K)])
    rot = (K - 1) * (K - 2) // 2
    for beta in (.05, .5, .9):
        q = (K - 1) / (beta + K - 1)
        while True:                                   # b away from the hyperplanes b.w_k = 0
            b = rng.normal(size=K - 1); b *= .5 * np.sqrt(q * (1 - q)) / np.linalg.norm(b)
            if np.abs(W[:-1].T @ b).min() > .15 / K * np.linalg.norm(b): break
        def matrix(d): return np.block([[q * np.eye(K - 1), b[:, None]], [b[None], np.array([[d]])]])
        d0 = b @ b / q
        e0 = np.linalg.eigvalsh(second_order(matrix(d0), W, beta))
        gap = e0[rot]; assert abs(e0[:rot]).max(initial=0) < 1e-12 and gap > 1e-6
        M = matrix(d0 + gap / (8 * K * (1 - q)))      # uses (sum t)^2 <= K |t|^2
        ev = np.linalg.eigvalsh(M); assert 0 < ev[0] and ev[-1] < 1
        e = np.linalg.eigvalsh(second_order(M, W, beta))
        assert abs(e[:rot]).max(initial=0) < 1e-12 and e[rot] > gap / 2
        base = loss(W.ravel(), M, beta, K); worst = 0
        for _ in range(5):
            r = minimize(loss, (W + 1e-3 * rng.normal(size=W.shape)).ravel(), args=(M, beta, K), method="BFGS", options={"gtol": 1e-9})
            V = r.x.reshape(K, K); V = V / np.linalg.norm(V, axis=0)
            assert abs(r.fun - base) < 1e-9
            worst = max(worst, np.abs(V[-1]).max())
        glob = min(minimize(loss, rng.normal(size=K * K), args=(M, beta, K), method="BFGS").fun for _ in range(20))
        print(f"K {K} beta {beta}: smallest eigenvalue across rotations {e[rot]:.1e}, rank of M {np.sum(ev > 1e-12)}, "
              f"loss {base:.4f}, lowest loss found {glob:.4f}, distance to S after minimizing {worst:.0e}")
