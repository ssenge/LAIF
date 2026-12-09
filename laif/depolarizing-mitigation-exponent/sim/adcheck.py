"""Proposition 6 checks for amplitude damping A_g: the decomposition A^{-1} = (1/(1-g)) P - (g/(1-g)) R with P phase
damping (x, y scaled by sqrt(1-g)) and R the reset to |0>, the value ||A^{-1}(|1><1|)||_1 = (1+g)/(1-g), and the
bounds of Proposition 6 against dense values for n <= 4 and random pairs."""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[v] = "1"
import numpy as np
from ad import ad_inv_1, ad_fwd_1, ad_inv
rng = np.random.default_rng(0)
for g in (0.1, 0.3, 0.5, 0.9):
    for _ in range(5):
        X = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        Pd = np.array([[X[0, 0], np.sqrt(1 - g) * X[0, 1]], [np.sqrt(1 - g) * X[1, 0], X[1, 1]]])
        R = np.trace(X) * np.diag([1., 0])
        assert np.allclose(ad_inv_1(X, g), Pd / (1 - g) - g / (1 - g) * R)
        assert np.allclose(ad_inv_1(ad_fwd_1(X, g), g), X)
    v = np.abs(np.linalg.eigvalsh(ad_inv_1(np.diag([0., 1]), g))).sum()
    assert abs(v - (1 + g) / (1 - g)) < 1e-12
    for n in (1, 2, 3, 4):
        d = 2 ** n; up = ((1 + g) / (1 - g)) ** n; lo = ((1 + g) / (1 - g)) ** (n - 1) / (1 - g)
        e1 = np.zeros(d); e1[-2] = 1; e2 = np.zeros(d); e2[-1] = 1          # |1..10>, |1..11>
        val = np.abs(np.linalg.eigvalsh(ad_inv(np.outer(e1, e1) - np.outer(e2, e2), n, g))).sum() / 2
        assert abs(val - lo) < 1e-9 * lo, (g, n, val, lo)
        for _ in range(10):
            M = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)); Q, _r = np.linalg.qr(M)
            a, b = Q[:, 0], Q[:, 1]
            s = np.abs(np.linalg.eigvalsh(ad_inv(np.outer(a, a.conj()) - np.outer(b, b.conj()), n, g))).sum() / 2
            assert s <= up + 1e-9
print("amplitude damping checks ok")
