"""Random test of Theorem 1(b): local minima with rank M >= K + 1 span a top-R subspace.
The loss does not see the scale of the columns, so the gradient is judged at unit columns, with restarts from there."""
import numpy as np
from scipy.optimize import minimize

r = np.random.default_rng(11)
n = skipped = 0
worst = 0.0
for _ in range(400):
    K = int(r.integers(2, 5)); D = K + int(r.integers(1, 3))
    lam = np.sort(r.uniform(.05, .98, D))[::-1]; beta = 10 ** r.uniform(-1.5, 1)

    def f(x):
        B = x.reshape(D, K); s = np.linalg.norm(B, axis=0); W = B / s; MW = lam[:, None] * W; C = W.T @ MW
        c = np.diag(C); F = np.diag(1 - c) - beta * (C - np.diag(c))
        g = -4 * MW @ F; g = (g - W * (W * g).sum(0)) / s
        return ((1 - c) ** 2).sum() + beta * ((C ** 2).sum() - (c ** 2).sum()), g.ravel()

    x = r.normal(size=D * K)
    for _ in range(60):
        x = minimize(f, x, jac=True, method="BFGS", options=dict(gtol=1e-11, maxiter=2000)).x.reshape(D, K)
        x = (x / np.linalg.norm(x, axis=0)).ravel()
        if np.abs(f(x)[1]).max() < 1e-9:
            break
        x = x + 1e-4 * r.normal(size=x.size)
    else:
        skipped += 1
        continue
    U, s, _ = np.linalg.svd(x.reshape(D, K)); R = int((s > 1e-5).sum())
    n += 1; worst = max(worst, np.linalg.norm(U[R:, :R]))
print(f"{n} converged, {skipped} not converged, largest distance to a top-R subspace {worst:.1e}")
assert worst < 1e-4
