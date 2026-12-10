"""Spectral bound for invariant r-local Max-Cut algorithms on D-regular graphs of large girth.
Covariance Sigma = sum_{k<=2r} rho_k A_k, A_k = distance-k adjacency = q_k(A) (q_0=1, q_1=x, q_2=x^2-D,
q_{k+1} = x q_k - (D-1) q_{k-1}). PSD on the spectrum; graphs of girth -> inf have spectra dense in
[-2 sqrt(D-1), 2 sqrt(D-1)] (Kesten-McKay), so p(x) = sum rho_k q_k(x) >= 0 there; also p(D) >= 0.
rho_0 = 1, |rho_k| <= 1. Maximize C = -rho_1 sqrt(D)/2 (cut 1/2 + C/sqrt(D)). LP on a fine grid (upper bound up to
grid error; check with a finer grid)."""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[v] = "1"
import numpy as np
from scipy.optimize import linprog

def qk(x, D, K):
    Q = [np.ones_like(x), x.copy()]
    if K >= 2: Q.append(x * x - D)
    for k in range(2, K): Q.append(x * Q[k] - (D - 1) * Q[k - 1])
    return np.array(Q[:K + 1])

def Cr(D, r, ng=20001):
    K = 2 * r; b = 2 * np.sqrt(D - 1)
    x = np.concatenate([np.linspace(-b, b, ng), [float(D)]])
    sc = (D - 1.0) ** (np.arange(K + 1) / 2)          # scaled variables sigma_k = rho_k (D-1)^{k/2}
    Q = qk(x, D, K) / sc[:, None]
    Q[:, -1] /= D                                     # the row x = D only needs its sign; rescale it
    c = np.zeros(K); c[0] = 1.0                       # minimize sigma_1
    res = linprog(c, A_ub=-Q[1:].T, b_ub=Q[0], bounds=[(-s_, s_) for s_ in sc[1:]], method="highs")
    assert res.status == 0, res.message
    rho = res.x / sc[1:]
    return -rho[0] * np.sqrt(D) / 2, rho

if __name__ == "__main__":
    for D in (3, 10, 100, 10000):
        print("D", D, " ".join("r%d %.4f" % (r, Cr(D, r)[0]) for r in range(1, 9)), flush=True)
