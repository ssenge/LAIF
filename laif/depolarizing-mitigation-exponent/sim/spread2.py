"""S_n = max over orthogonal pure psi, phi of ||D^{-1 (x) n}(psi - phi)||_1 / 2 for local depolarizing D_eps (fast per-qubit maps)."""
import os, sys
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[v] = "1"
import numpy as np
from scipy.optimize import minimize
def inv(X, n, eps):
    T = X.reshape([2] * (2 * n))
    for k in range(n):
        tr = np.trace(T, axis1=k, axis2=n + k)                       # partial trace over qubit k
        I = np.expand_dims(np.expand_dims(tr, k), n + k) * np.eye(2).reshape([1] * k + [2] + [1] * (n - 1) + [2] + [1] * (n - 1 - k))
        T = (T - eps * I / 2) / (1 - eps)
    return T.reshape(2 ** n, 2 ** n)
def pair(x, d):
    v = (x[:2 * d] + 1j * x[2 * d:]).reshape(2, d); q, _ = np.linalg.qr(v.T)
    return np.outer(q[:, 0], q[:, 0].conj()) - np.outer(q[:, 1], q[:, 1].conj())
f = lambda x, n, eps: -np.abs(np.linalg.eigvalsh(inv(pair(x, 2 ** n), n, eps))).sum() / 2
if __name__ == "__main__":
    n = int(sys.argv[1]); tries = int(sys.argv[2]); rng = np.random.default_rng(n)
    for eps in (0.01, 0.1, 0.3):
        b = max(-minimize(f, rng.normal(size=4 * 2 ** n), args=(n, eps), method="BFGS", options={"maxiter": 20000}).fun for _ in range(tries))
        print(f"n={n} eps={eps}: S={b:.6f} S(1-eps)^n={b * (1 - eps) ** n:.6f} PEC={((1 + eps / 2) / (1 - eps)) ** n:.6f}", flush=True)
