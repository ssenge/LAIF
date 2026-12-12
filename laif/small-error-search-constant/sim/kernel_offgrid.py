"""Weighted measure w_k = 1 - k/N on k=1..N-1. Kernel K(x,x) = sum_j p_j(x)^2 (orthonormal p_j).
Prints max over real x in [0,N] of sigma(x)^2 K(x,x) / K(0,0) and where it is attained (must be <= 1 for the
kernel polynomial b = K(.,0)/K(0,0) to satisfy |sigma b| <= 1 on the continuum)."""
import sys, numpy as np
def run(N, d, sub=20):
    k = np.arange(1, N, dtype=float); w = 1 - k / N; w = w / w.sum()
    xs = np.linspace(0, N, sub * N + 1)
    pp_k = np.zeros_like(k); p_k = np.ones_like(k) / np.sqrt(w.sum())
    pp_x = np.zeros_like(xs); p_x = np.ones_like(xs) / np.sqrt(w.sum()); bp = 0.0
    Kx = p_x ** 2
    for j in range(d):
        a = np.sum(w * k * p_k * p_k)
        q_k = (k - a) * p_k - bp * pp_k; q_x = (xs - a) * p_x - bp * pp_x
        b = np.sqrt(np.sum(w * q_k * q_k))
        pp_k, p_k, pp_x, p_x, bp = p_k, q_k / b, p_x, q_x / b, b
        Kx += p_x ** 2
    r = (1 - xs / N) * Kx / Kx[0]
    i = np.argmax(r[1:]) + 1
    return r[i], xs[i], np.log(Kx[0])
for N, d in [(400, 40), (400, 80), (1600, 160), (1600, 240)]:
    m, x, lk = run(N, d)
    print(N, d, "s", d * d / N, "lnK0", round(lk, 2), "max ratio", m, "at x", x)
