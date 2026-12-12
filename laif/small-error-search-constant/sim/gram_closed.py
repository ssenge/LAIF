"""Christoffel function K_d = sum_{j<=d} phi_j(0)^2 of the uniform measure on {1..N}, evaluated one step outside.
Exact rational arithmetic for small N to guess a closed form of phi_j(0)^2."""
from fractions import Fraction as F
import sys
def orth_vals(N, d):
    pts = list(range(1, N + 1))
    # monic orthogonal polys via Stieltjes, exact
    P_prev = [F(0)] * N; P = [F(1)] * N; z_prev, z = F(0), F(1); b_prev = F(0)
    out = []
    for j in range(d + 1):
        nrm = sum(p * p for p in P)
        out.append(z * z / nrm)           # phi_j(0)^2 for orthonormal phi_j = P_j/||P_j|| (weight 1 per point)
        if j == d: break
        a = sum(x * p * p for x, p in zip(pts, P)) / nrm
        Q = [(x - a) * p - b_prev * pp for x, p, pp in zip(pts, P, P_prev)]
        zq = (0 - a) * z - b_prev * z_prev
        b_prev = sum(q * q for q in Q) / nrm
        P_prev, P, z_prev, z = P, Q, z, zq
    return out
if __name__ == "__main__":
    N = int(sys.argv[1]); v = orth_vals(N, min(N - 1, 8))
    for j, x in enumerate(v): print(j, x)
