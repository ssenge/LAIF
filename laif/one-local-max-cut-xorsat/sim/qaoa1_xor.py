"""Large-D QAOA_1 coefficient for Max-q-XORSAT on (D+1)-regular q-uniform hypergraphs of girth > 3:
<Z_e> = sin 2g' sum_{k odd} C(q,k) c^{q-k} s^k (-1)^{(k-1)/2} cos(2g')^{Dk}  (g' = g/sqrt D) ->
nu_QAOA1(q) = sqrt(2/q) max_{g,b} g Im[(cos 2b + i sin 2b e^{-2 g^2})^q].
Compare with the classical one-local bound nu_cl(q) = sqrt(q/2) max_t (2 Phi(t) - 1)^{q-1} 2 phi(t)."""
import numpy as np
from scipy.stats import norm
from scipy.optimize import minimize
t = np.linspace(0, 6, 600001)
for q in range(2, 11):
    f = lambda x: -x[0] * np.imag((np.cos(2 * x[1]) + 1j * np.sin(2 * x[1]) * np.exp(-2 * x[0] ** 2)) ** q)
    best = min((minimize(f, [g0, b0], method="Nelder-Mead", options={"xatol": 1e-10, "fatol": 1e-12}) for g0 in (0.2, 0.4, 0.6) for b0 in np.linspace(0.05, 0.75, 8)), key=lambda r: r.fun)
    nq = np.sqrt(2 / q) * -best.fun
    ncl = np.sqrt(q / 2) * ((2 * norm.cdf(t) - 1) ** (q - 1) * 2 * norm.pdf(t)).max()
    print("q %2d  QAOA1 %.5f  classical one-local bound %.5f  diff %+.5f" % (q, nq, ncl, nq - ncl))
    if q == 2: assert abs(nq - 0.5 * np.exp(-0.5)) < 1e-6
    if q == 3: assert abs(nq - 0.2706) < 1e-4
    if q == 4: assert abs(nq - 0.2517) < 1e-4
