"""Deep layered circuits: ||N^-1(psi - phi)||_1 / 2 <= 2^{(n-1)/2} q^{-nL} for every circuit (Hilbert-Schmidt bound),
and identity layers with the GHZ pair give q^{-nL}. Dense check for n = 3, L = 1..4 with random unitary layers."""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[v] = "1"
import numpy as np
from spread2 import inv
def haar(d, rng):
    Q, R = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))
    return Q * (np.diag(R) / abs(np.diag(R)))
def ninv(X, Us, n, eps):          # N^-1 = U_1^-1 D^-1 U_2^-1 D^-1 ... U_L^-1 D^-1
    for U in reversed(Us):
        X = inv(X, n, eps); X = U.conj().T @ X @ U
    return X
rng = np.random.default_rng(1); n, d = 3, 8
for eps in (0.05, 0.3):
    q = 1 - eps
    for L in (1, 2, 3, 4):
        Us = [haar(d, rng) for _ in range(L)]
        for _ in range(20):
            a, b = haar(d, rng)[:, 0], haar(d, rng)[:, 1]
            Y = ninv(np.outer(a, a.conj()) - np.outer(b, b.conj()), Us, n, eps)
            v = np.abs(np.linalg.eigvalsh((Y + Y.conj().T) / 2)).sum() / 2
            assert v <= 2 ** ((n - 1) / 2) * q ** (-n * L) + 1e-9, (eps, L, v)
        g = np.zeros(d); g[0] = g[-1] = 1 / np.sqrt(2); h = g.copy(); h[-1] *= -1
        Y = ninv(np.outer(g, g) - np.outer(h, h), [np.eye(d)] * L, n, eps)
        v = np.abs(np.linalg.eigvalsh(Y)).sum() / 2
        assert abs(v - q ** (-n * L)) < 1e-9 * v, (eps, L, v)
for eps, H in ((0.01, 0.07529), (0.001, 0.01005)):
    print(eps, "PEC optimal for L <=", int(1 / H), "; PEC beaten for L >", round(np.log(2) / (2 * np.log(1 + eps / 2)), 1))
print("deep checks ok")
