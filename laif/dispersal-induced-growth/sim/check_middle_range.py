"""Lambda(m,T) >= mu(U) - m d - C (1+log T)/T for 1/T <= m <= 1 on random networks (assert with C = 12)."""
import numpy as np
from proof_common import Lam, mu
rng = np.random.default_rng(3); worst = 0.0
for _ in range(40):
    n, K = rng.integers(2, 4), rng.integers(2, 4); sig = rng.dirichlet(np.ones(K)*3); R = rng.uniform(-2, 1, (K, n)); L = []
    for k in range(K):
        N = rng.uniform(.3, 1.5, (n, n))*(rng.random((n, n)) < .5); np.fill_diagonal(N, 0); L.append(N - np.diag(N.sum(0)))
    d = max(np.abs(np.diag(l)).max() for l in L); U = mu([np.diag(R[k]) + L[k] for k in range(K)], sig, R)
    for T in (50., 500., 5000.):
        for m in np.geomspace(1/T, 1, 5):
            worst = max(worst, (U - m*d - Lam([np.diag(R[k]) + m*L[k] for k in range(K)], sig, T))*T/(1 + np.log(T)))
print("largest C needed:", worst); assert worst < 12
