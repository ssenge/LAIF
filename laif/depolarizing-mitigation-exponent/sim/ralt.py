"""R_m = max_{psi, ||S|| <= 1} <psi| D^{-1 (x) m}(S) |psi> by alternating maximization (monotone), random restarts plus Bell/GHZ seeds."""
import os, sys
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[v] = "1"
import numpy as np
from spread2 import inv
def climb(v, m, eps, it=300):
    val = 0
    for _ in range(it):
        Y = inv(np.outer(v, v.conj()), m, eps); w, V = np.linalg.eigh(Y); S = (V * np.sign(w)) @ V.conj().T
        new = np.abs(w).sum()
        w2, V2 = np.linalg.eigh(inv(S, m, eps)); v = V2[:, -1]
        if new - val < 1e-12: break
        val = new
    return val, v
if __name__ == "__main__":
    m, tries = int(sys.argv[1]), int(sys.argv[2]); rng = np.random.default_rng(m); d = 2 ** m
    for eps in (0.1, 0.3):
        q = 1 - eps; best = 0
        for t in range(tries):
            v = rng.normal(size=d) + 1j * rng.normal(size=d); v /= np.linalg.norm(v)
            best = max(best, climb(v, m, eps)[0])
        bell = ((3 - q * q) / 2) ** (m // 2) * (1 if m % 2 == 0 else 1)
        print(f"m={m} eps={eps}: R q^m={best * q ** m:.6f} rate={(best * q ** m) ** (1 / m):.5f} Bell-pairs q^m-norm {bell:.6f} Bell rate {np.sqrt((3 - q * q) / 2):.5f} PEC {1 + eps / 2:.5f}", flush=True)
