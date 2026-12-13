"""One prototype splitting off from K - 1 (isotropic R = rho I): Phi along this family is a 1D function of sigma,
  h(sigma) = rho tt E log(e^{sigma g/tt} + K - 1) - ts E log(e^{sigma g/ts} + K - 1) - (rho tt - ts) log K.
Fourth-order prediction: subcritical (h > 0 somewhere for rho kappa slightly below 1) iff K^2 - 6K + 6 > 0, K >= 5.
"""
import numpy as np
x = np.linspace(-12, 12, 48001); wq = np.exp(-x ** 2 / 2) / np.sqrt(2 * np.pi) * (x[1] - x[0])
def ElogK(a, K):  # E log(e^{a g} + K - 1), stable
    t = a * x; return wq @ (np.maximum(t, np.log(K - 1)) + np.log1p(np.exp(-np.abs(t - np.log(K - 1)))))
def h(s, K, rho, ts, tt):
    return rho * tt * ElogK(s / tt, K) - ts * ElogK(s / ts, K) - (rho * tt - ts) * np.log(K)
rho, ts = 0.8, 0.1
S = np.linspace(1e-3, 3, 1500)
for K in (2, 3, 4, 5, 6, 8, 16, 64, 1024, 65536):
    # largest rho kappa < 1 ... find the smallest rho kappa at which the family has a point with h > 0
    lo = None
    for rk in np.arange(0.70, 1.0001, 0.005):
        tt = ts * rho / rk
        if max(h(s, K, rho, ts, tt) for s in S) > 1e-10:
            lo = rk; break
    assert (lo is None) == (K <= 4) or K in (5, 6)  # K = 5, 6: onset within the 0.005 grid of 1
    print("K = %6d: K^2-6K+6 = %8d; spike family has Phi > Phi(uniform) from rho kappa = %s" % (K, K * K - 6 * K + 6, "%.3f" % lo if lo else "> 1"))
