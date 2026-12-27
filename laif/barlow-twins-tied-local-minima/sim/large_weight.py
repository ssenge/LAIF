"""Theorem 5: for beta >= 1 and rank M = K, local minima of rank K-1 with positive correlations span top-(K-1) subspaces."""
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(1)
found = 0; worst = 0
for K in (2, 3, 4):
    for _ in range(300):
        beta = rng.uniform(1, 5)
        U = np.linalg.qr(rng.normal(size=(K, K)))[0]
        M = U @ np.diag(rng.uniform(0, 1, K)) @ U.T
        def f(x):                                     # value and gradient of the loss in B
            B = x.reshape(K, K); s = np.linalg.norm(B, axis=0); W = B / s
            C = W.T @ M @ W; c = np.diag(C)
            F = -beta * C; F[np.diag_indices(K)] = 1 - c
            g = -4 * M @ W @ F; g = (g - W * (W * g).sum(0)) / s
            return ((1 - c)**2).sum() + beta * ((C**2).sum() - (c**2).sum()), g.ravel()
        r = minimize(f, rng.normal(size=K * K), jac=True, method="BFGS", options={"gtol": 1e-10, "maxiter": 5000})
        if np.abs(r.jac).max() > 1e-8: continue
        W = r.x.reshape(K, K); W = W / np.linalg.norm(W, axis=0)
        Q, sv, _ = np.linalg.svd(W)
        if sv[-1] > 1e-5 or sv[-2] < 1e-3: continue   # keep rank K-1
        S = Q[:, :-1]
        if np.linalg.eigvalsh(S.T @ M @ S)[0] < 1e-4: continue
        top = np.linalg.eigh(M)[1][:, 1:]
        found += 1; worst = max(worst, np.linalg.norm(S @ S.T - top @ top.T))
assert found > 50 and worst < 1e-3
print(found, "local minima of rank K-1, largest distance to the top-(K-1) subspace %.1e" % worst)
