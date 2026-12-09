"""Checks for the one-copy mitigation exponent (asserts):
(1) PEC identity: (D^-1)^{(x)n} = sum_E c_E E . E^dag with c_I = (1 + 3/q)/4, c_X = c_Y = c_Z = (1 - 1/q)/4, sum |c| = gamma^n;
(2) unbiasedness of measuring D^-1(A) on D(psi), and spread = eigenvalue spread of D^-1(A);
(3) S_3 >= (3 - q^2)/(2 q^3) from psi = Bell_13 (x) |0>_2, phi = Bell_13 (x) |1>_2;
(4) S_n >= ||D^-1 rho||_1 / q for rho (x) Z, and ||D^-1 rho||_1 >= gamma^m (2 P_ML - 1) (coset.py);
(5) the threshold eps* from h(p) + p log2 3 = 1 with p = 3 eps / (2 (2 + eps)).
usage: checks.py"""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[v] = "1"
import numpy as np, itertools
from spread2 import inv
P = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1])]
def kron(*a):
    out = np.eye(1)
    for x in a: out = np.kron(out, x)
    return out
rng = np.random.default_rng(7)
for n in (1, 2, 3):
    for eps in (0.05, 0.2, 0.5):
        q = 1 - eps; c = [(1 + 3 / q) / 4] + [(1 - 1 / q) / 4] * 3
        X = rng.normal(size=(2 ** n, 2 ** n)) + 1j * rng.normal(size=(2 ** n, 2 ** n)); X = X + X.conj().T
        pec = sum(np.prod([c[k] for k in idx]) * kron(*[P[k] for k in idx]) @ X @ kron(*[P[k] for k in idx]).conj().T
                  for idx in itertools.product(range(4), repeat=n))
        assert np.allclose(pec, inv(X, n, eps))                                               # (1)
        assert abs(sum(abs(np.prod([c[k] for k in idx])) for idx in itertools.product(range(4), repeat=n)) - ((1 + eps / 2) / q) ** n) < 1e-9
        # (2) D(rho) = (inv)^{-1}: D = q id + (1-q) replacer per qubit; check tr(D^-1(A) D(psi)) = tr(A psi)
        A = rng.normal(size=(2 ** n, 2 ** n)); A = A + A.T
        v = rng.normal(size=2 ** n) + 1j * rng.normal(size=2 ** n); v /= np.linalg.norm(v); psi = np.outer(v, v.conj())
        Dpsi = psi.copy().reshape([2] * (2 * n))
        for k in range(n):
            tr = np.trace(Dpsi, axis1=k, axis2=n + k)
            I = np.expand_dims(np.expand_dims(tr, k), n + k) * np.eye(2).reshape([1] * k + [2] + [1] * (n - 1) + [2] + [1] * (n - 1 - k))
            Dpsi = q * Dpsi + (1 - q) * I / 2
        Dpsi = Dpsi.reshape(2 ** n, 2 ** n)
        assert abs(np.trace(inv(A, n, eps) @ Dpsi) - np.trace(A @ psi)) < 1e-9
for eps in (0.05, 0.1, 0.3):                                                                    # (3)
    q = 1 - eps; b = np.zeros(4); b[[0, 3]] = 1 / np.sqrt(2)
    bell = np.outer(b, b).reshape(2, 2, 2, 2)                     # qubits (1,3)
    def emb(z):                                                   # Bell on qubits 1,3, |z> on qubit 2 -> 3-qubit density
        e = np.zeros(2); e[z] = 1
        return np.einsum("acbd,ef->aecbfd", bell, np.outer(e, e)).reshape(8, 8)
    S3 = np.abs(np.linalg.eigvalsh(inv(emb(0) - emb(1), 3, eps))).sum() / 2
    assert abs(S3 - (3 - q * q) / (2 * q ** 3)) < 1e-12
    print(f"eps={eps}: S_3 = (3 - q^2)/(2 q^3) = {S3:.6f}, (1-eps)^-3 = {q ** -3:.6f}, PEC {((1 + eps / 2) / q) ** 3:.6f}")
from scipy.optimize import brentq                                                                # (5)
H = lambda p: -(1 - p) * np.log2(1 - p) - p * np.log2(p / 3)
pst = brentq(lambda p: H(p) - 1, 0.01, 0.5); est = brentq(lambda e: 3 * e / (2 * (2 + e)) - pst, 0.01, 1)
assert abs(pst - 0.18929) < 1e-4 and abs(est - 0.28883) < 1e-4
print(f"p* = {pst:.6f}, eps* = {est:.6f}")
import coset                                                                                     # (4)
rng2 = np.random.default_rng(3)
for m, eps in ((6, 0.1), (8, 0.05)): coset.check(m, eps, rng2)
print("checks ok")
