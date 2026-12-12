"""Discrete extremal problems on k=1..N, solved as LPs in an orthonormal (Stieltjes) basis.
mode 'plain': G = ln max{ q(0) : deg q <= d, |q(k)| <= 1, k=1..N }   (polynomial-method side, up to positivity)
mode 'qsp'  : G = ln max{ b(0) : deg b <= d, |sqrt(1-k/N) b(k)| <= 1 } (single-register amplitude-amplification side;
              failure probability = eps with ln(1/eps) = 2G, phase-oracle calls = d )
Prints N, d, s=d^2/N, G, G/s."""
import sys, numpy as np
from scipy.optimize import linprog

def basis(N, d):
    k = np.arange(1, N + 1, dtype=float)
    w = np.ones(N) / N
    P = np.zeros((d + 1, N)); P0 = np.zeros(d + 1)
    p_prev = np.zeros(N); p = np.ones(N); z_prev = 0.0; z = 1.0
    beta_prev = 0.0
    nrm = np.sqrt(np.sum(w * p * p)); p /= nrm; z /= nrm
    for j in range(d + 1):
        P[j] = p; P0[j] = z
        if j == d: break
        a = np.sum(w * k * p * p)
        q = (k - a) * p - beta_prev * p_prev; zq = (0 - a) * z - beta_prev * z_prev
        q -= P[: j + 1].T @ (P[: j + 1] @ (w * q))   # reorthogonalize (point values only)
        b = np.sqrt(np.sum(w * q * q))
        p_prev, z_prev, beta_prev = p, z, b
        p, z = q / b, zq / b
    return P, P0

def G(N, d, mode):
    P, P0 = basis(N, d)
    lim = np.ones(N) if mode == "plain" else 1 / np.sqrt(1 - np.arange(1, N + 1) / N + 1e-300)
    if mode == "qsp": lim[-1] = 1e30  # sigma_N = 0, no constraint at k=N
    sc = np.abs(P0).max()
    A = np.vstack([P.T, -P.T])
    res = linprog(-P0 / sc, A_ub=A, b_ub=np.r_[lim, lim], bounds=[(None, None)] * (d + 1), method="highs",
                  options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10})
    assert res.status == 0, res.message
    return np.log(-res.fun * sc)

if __name__ == "__main__":
    mode, N = sys.argv[1], int(sys.argv[2])
    for d in map(int, sys.argv[3:]):
        g = G(N, d, mode); s = d * d / N
        print(mode, N, d, round(s, 4), g, g / s, flush=True)
