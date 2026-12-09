# LP: smallest max over A=[pi/6,pi/4] of a real trig polynomial T of degree D with
# 0 <= T <= 1 on a fine grid of the circle and T(pi/4 + h) >= 0.9.
# Lemma: log(1/M) <= (log(1/0.9) + 4 D h) / c0, i.e. log(1/M)/(D h) stays bounded as h -> 0,
# while the outward Chebyshev bound alone would allow log(1/M) ~ D sqrt(h).
import numpy as np
from scipy.optimize import linprog
a, b = np.pi / 6, np.pi / 4
def min_M(D, h, N=3000):
    th = np.linspace(0, 2 * np.pi, N, endpoint=False)
    thA = np.linspace(a, b, 400)
    basis = lambda t: np.hstack([np.cos(np.outer(t, range(D + 1))), np.sin(np.outer(t, range(1, D + 1)))])
    B, BA, Bs = basis(th), basis(thA), basis(np.array([b + h]))
    nv = B.shape[1]
    c = np.zeros(nv + 1); c[-1] = 1                    # minimize M
    A_ub = np.vstack([np.hstack([B, np.zeros((N, 1))]),   # T <= 1
                      np.hstack([-B, np.zeros((N, 1))]),  # T >= 0
                      np.hstack([BA, -np.ones((len(thA), 1))]),  # T <= M on A
                      np.hstack([-Bs, np.zeros((1, 1))])])       # T(theta*) >= 0.9
    b_ub = np.concatenate([np.ones(N), np.zeros(N), np.zeros(len(thA)), [-0.9]])
    r = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(None, None)] * nv + [(0, 1)], method="highs")
    assert r.status == 0, r.message
    return max(r.x[-1], 1e-15)
rows = []
for h in [0.08, 0.04, 0.02]:
    for D in [20, 40, 60]:
        M = min_M(D, h)
        if M < 1e-9: continue                      # LP accuracy floor
        rows.append((h, D, M, np.log(1 / M) / (D * h), np.log(1 / M) / (D * np.sqrt(h))))
        print(f"h={h} D={D} M={M:.2e} log(1/M)/(Dh)={rows[-1][3]:.2f} log(1/M)/(D sqrt h)={rows[-1][4]:.3f}")
c0 = 0.0745
for h, D, M, r1, _ in rows:
    assert np.log(1 / M) <= (np.log(1 / 0.9) + 4 * D * h) / c0 + 1e-6, (h, D, M)
print("ok")
