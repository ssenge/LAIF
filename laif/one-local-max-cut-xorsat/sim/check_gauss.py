"""Checks of Theorem 1: (a) q_k orthogonal w.r.t. Kesten-McKay with norms n_k = D(D-1)^{k-1};
(b) C_r(D) = lambda_max(q_{r+1})/(2 sqrt D) equals the LP value of spec_r.py; (c) large-D limit cos(pi/(r+2))."""
import numpy as np
from scipy.integrate import quad
from spec_r import qk, Cr

def km(x, D):
    b2 = 4 * (D - 1)
    return D * np.sqrt(max(b2 - x * x, 0.0)) / (2 * np.pi * (D * D - x * x))

def qpoly(D, K):                         # coefficient arrays (numpy poly1d) of q_0..q_K
    Q = [np.poly1d([1.0]), np.poly1d([1.0, 0.0]), np.poly1d([1.0, 0.0, -float(D)])]
    for k in range(2, K): Q.append(np.poly1d([1.0, 0.0]) * Q[k] - (D - 1) * Q[k - 1])
    return Q[:K + 1]

for D in (3, 4, 10):
    b = 2 * np.sqrt(D - 1); Q = qpoly(D, 8)
    for j in range(6):
        for k in range(j, 6):
            v = quad(lambda x: Q[j](x) * Q[k](x) * km(x, D), -b, b, limit=200)[0]
            nk = 1.0 if k == 0 else D * (D - 1) ** (k - 1)
            assert abs(v - (nk if j == k else 0.0)) < 1e-6 * max(1, nk), (D, j, k, v)
    for r in range(1, 7):
        lam = max(np.roots(Q[r + 1].coeffs).real)
        c_exact = lam / (2 * np.sqrt(D)); c_lp = Cr(D, r, ng=40001)[0]
        assert abs(c_exact - c_lp) < 2e-4, (D, r, c_exact, c_lp)
        print("D %2d r %d  C_r exact %.6f  LP %.6f" % (D, r, c_exact, c_lp))
for r in range(1, 8):                      # large D: lambda_{r+1}/(2 sqrt D) -> cos(pi/(r+2))
    D = 1e6; lam = max(np.roots(qpoly(D, r + 1)[r + 1].coeffs).real)
    assert abs(lam / (2 * np.sqrt(D)) - np.cos(np.pi / (r + 2))) < 1e-5
assert abs(max(np.roots(qpoly(3, 3)[3].coeffs).real) / (2 * np.sqrt(3)) - np.sqrt(5) / (2 * np.sqrt(3))) < 1e-12
print("Gauss-rule bound checks ok")
