"""Certificate part 2: nu_QAOA1(q) > nu_cl(q) for 41 <= q, in blocks [q1, q2] with q2 <= 1.02 q1 up to 1e6, then analytic.
QAOA_1 lower bound (README, proof of Theorem 3): with tan 2b = tan(pi/(2q)) / w, w = e^{-2g^2}: Im = |z|^q >= exp(-1.3216 e^{4g^2}/q),
so on a block nu_QAOA1(q) >= sqrt(2/q2) g exp(-1.3216 e^{4g^2}/q1) (any g).
Classical: K_q decreasing in q, so nu_cl(q) <= sqrt(q2/2) Kup(q1); Kup from a t-grid on [1, 14] with monotone factors
(log-space, relative slack 1e-9), t in [0, 1] bounded by (2 Phi(1) - 1)^{q-1} 2 phi(0), t >= 14 by 2 phi(14).
Analytic for q >= 1e6: K_q <= (sqrt(2 ln(q-1)) + 1)/(e (q-1)); QAOA with e^{4g^2} = 0.3 q; difference increasing in ln q."""
import numpy as np
from scipy.stats import norm
from scipy.special import log_ndtr
T = np.arange(1.0, 14.0 + 1e-12, 1e-4)
lp = np.log1p(-2 * np.exp(log_ndtr(-T)))              # log(2 Phi(t) - 1)
lphi = np.log(2 * norm.pdf(T))
def Kup(q):
    v = np.max((q - 1) * lp[1:] + lphi[:-1])           # hi for Phi factor, lo for phi factor
    tail = max((q - 1) * np.log(2 * norm.cdf(1.0) - 1) + np.log(2 * norm.pdf(0.0)), np.log(2 * norm.pdf(14.0)))
    return np.exp(max(v, tail)) * (1 + 1e-9)
def qlb(q1, q2):
    g = np.linspace(0.3, 3.0, 2701)
    return np.max(np.sqrt(2 / q2) * g * np.exp(-1.3216 * np.exp(4 * g * g) / q1)) * (1 - 1e-9)
assert np.tan(np.pi / 10) <= 1.035 * np.pi / 10
q1, nblk, worst = 41, 0, 9.0
while q1 < 10 ** 6:
    q2 = max(q1, int(np.floor(q1 * 1.02)))
    lb, ub = qlb(q1, q2), np.sqrt(q2 / 2) * Kup(q1)
    assert lb > ub, (q1, q2, lb, ub)
    worst = min(worst, lb / ub); nblk += 1; q1 = q2 + 1
print("blocks", nblk, "up to q =", q1 - 1, "worst ratio %.4f" % worst)
for L in np.linspace(np.log(1e6), 60, 2000):           # analytic tail, checked on a grid plus monotone in L
    q = np.exp(L)
    lb = np.sqrt(2 / q) * np.sqrt(np.log(0.3 * q)) / 2 * np.exp(-1.3216 * 0.3)
    ub = np.sqrt(q / 2) * (np.sqrt(2 * np.log(q - 1)) + 1) / (np.e * (q - 1))
    assert lb > ub, (q, lb, ub)
print("analytic tail from 1e6 ok; certificate part 2 ok")
