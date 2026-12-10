"""Certificate: nu_QAOA1(q) > nu_cl(q) for every q >= 5.
(a) 5 <= q <= 40: lower bound for QAOA_1 at one explicit (g, b) (mpmath, 40 digits), upper bound for
    K_q = max_t (2 Phi(t) - 1)^{q-1} 2 phi(t) on a t-grid using monotonicity of each factor (Phi up, phi down
    for t >= 0), tail t >= T bounded by 2 phi(T).
q >= 41: cert_q2.py."""
import numpy as np, mpmath as mp
from scipy.optimize import minimize
mp.mp.dps = 40
Phi = lambda t: mp.ncdf(t); phi = lambda t: mp.npdf(t)
def nu_q(q, g, b):
    g, b = mp.mpf(g), mp.mpf(b)
    z = (mp.cos(2 * b) + 1j * mp.sin(2 * b) * mp.e ** (-2 * g * g)) ** q
    return mp.sqrt(mp.mpf(2) / q) * g * mp.im(z)
def Kq_upper(q, T=12, N=24000):
    ts = [mp.mpf(T) * i / N for i in range(N + 1)]
    best = 2 * phi(mp.mpf(T))
    for lo, hi in zip(ts[:-1], ts[1:]):
        best = max(best, (2 * Phi(hi) - 1) ** (q - 1) * 2 * phi(lo))
    return best
for q in range(5, 41):
    f = lambda x: -float(nu_q(q, x[0], x[1]))
    r = min((minimize(f, [g0, b0], method="Nelder-Mead", options={"xatol": 1e-9, "fatol": 1e-12})
             for g0 in (0.3, 0.5, 0.7) for b0 in (0.02, 0.05, 0.1, 0.2)), key=lambda r: r.fun)
    lb = nu_q(q, *r.x); ub = mp.sqrt(mp.mpf(q) / 2) * Kq_upper(q)
    assert lb > ub, (q, lb, ub)
    print("q %2d  QAOA1 >= %.6f (g %.5f b %.5f)  classical <= %.6f  margin %.5f" % (q, lb, r.x[0], r.x[1], ub, lb - ub), flush=True)
print("certificate part 1 (5 <= q <= 40) ok; q >= 41 in cert_q2.py")
