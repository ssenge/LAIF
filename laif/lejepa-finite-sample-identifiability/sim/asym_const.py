"""Asymptotic constant of the whitened 1-D ERM over degree-1..K Hermite features (the estimator of erm_rate.py):
b_hat ~ -H^{-1} g_bar, H = diag(4 (rho - rho^k)), g_k = 2 dz dpsi_k - 2 (1 - rho)(z psi_k + z' psi_k') (gradient of the
normalized loss at Qz), plus the whitening term for the linear coefficient. Predicted n E err -> tr(H^{-1} Sigma H^{-1})
+ c_lin + (1 + rho)/2 (pooled mean). Compared with the simulated mean of n * err at n = 30000."""
import numpy as np, sys
from numpy.polynomial.hermite_e import hermegauss, hermeval
from math import factorial, sqrt
sys.argv = ["x"]; exec(open("sim/erm_rate.py").read().split("res = {}")[0])
x, w = hermegauss(90); w = w / w.sum(); Z, XI = np.meshgrid(x, x, indexing="ij"); W = np.outer(w, w)
def he(k, t): return hermeval(t, np.eye(k + 1)[k]) / sqrt(factorial(k))
def predict(rho):
    Zp = rho * Z + sqrt(1 - rho ** 2) * XI
    G = [2 * (Z - Zp) * (he(k, Z) - he(k, Zp)) - 2 * (1 - rho) * (Z * he(k, Z) + Zp * he(k, Zp)) for k in range(2, K + 1)]
    Sig = np.array([[(W * gi * gj).sum() for gj in G] for gi in G])
    Hd = np.array([4 * (rho - rho ** k) for k in range(2, K + 1)])
    # linear coefficient: empirical whitening of the 2n pooled values (z, z'); a - 1 ~ -(var_hat(z) - 1)/2,
    # var of the pooled mean of z^2 over correlated pairs: (2 + 2 rho^2 * 2)/(4) ... computed by quadrature
    q = (Z ** 2 + Zp ** 2) / 2; v_lin = (W * q * q).sum() - (W * q).sum() ** 2
    # pooled-mean term: n E (mean of h)^2 -> Var of the pooled mean of z over correlated pairs = (1 + rho) / 2
    return np.trace(Sig / np.outer(Hd, Hd)) + v_lin / 4 + (1 + rho) / 2
for rho in (0.3, 0.7, 0.95):
    pred = predict(rho); n = 30000
    sim = n * np.mean([erm_err(n, rho) for _ in range(150)])
    print(f"rho {rho}: predicted n*E err {pred:.3g}, simulated {sim:.3g}, ratio {sim / pred:.3f}")
    assert 0.85 < sim / pred < 1.18, (rho, pred, sim)
print("asym_const: asymptotic constant matches simulation: ok")
