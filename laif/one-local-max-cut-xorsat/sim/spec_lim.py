"""D -> inf limit of spec_r.py: p(t) = 1 + sum_{k=1}^{2r} s_k U_k(cos t) >= 0 on (0, pi), U_k(cos t) = sin((k+1)t)/sin t;
maximize C = -s_1 / 2. Compare with cos(pi/(r+2))."""
import numpy as np
from scipy.optimize import linprog
for r in range(1, 11):
    K = 2 * r; t = np.linspace(1e-6, np.pi - 1e-6, 40001)
    U = np.array([np.sin((k + 1) * t) / np.sin(t) for k in range(1, K + 1)])
    c = np.zeros(K); c[0] = 1.0
    res = linprog(c, A_ub=-U.T, b_ub=np.ones(len(t)), bounds=[(-50, 50)] * K, method="highs")
    C = -res.x[0] / 2
    print("r %2d  C_lim %.6f  cos(pi/(r+2)) %.6f  diff %.1e   s = %s" % (r, C, np.cos(np.pi / (r + 2)), C - np.cos(np.pi / (r + 2)), np.round(res.x[:4], 4)))
