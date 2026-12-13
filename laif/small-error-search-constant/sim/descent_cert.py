"""Interval check of the table of Theorem 5 (sim/descent.py).

For each table entry (N = 10^10, the r and beta chosen by descent.py) it recomputes the stage parameters with
descent.total, then checks in mpmath interval arithmetic, for every stage i (counted from the bottom):
  (a) the fixed-point length: 2l + 1 >= arccosh(dp^-1/2) / arccosh((1 - K/N)^-1/2), or l = 0 and K/N >= 1 - dp;
  (b) the stage failure p_i = sum_j Bin(J, 1-dp)(j) P(Poisson(ln beta_i) >= j) <= e^-L / 2^(i+1),
      with the Poisson tail summed to j + M plus a geometric remainder bound;
and that the query count equals the table value. Usage: python descent_cert.py
"""
import math
from mpmath import iv, mpf
import descent as D

iv.dps = 50

def acosh(x):   # interval arccosh for x >= 1
    return iv.log(x + iv.sqrt(x * x - 1))

def pois_tail_up(mu, j, M=400):   # upper bound on P(Poisson(mu) >= j), mu an interval
    if j <= 0: return iv.mpf(1)
    t = iv.exp(-mu) * mu ** j / iv.factorial(j)
    s = iv.mpf(0)
    for k in range(j, j + M):
        s += t; t = t * mu / (k + 1)
    q = mu / (j + M + 1)                     # ratio bound for the remaining terms
    assert q.b < 1
    return s + t / (1 - q)

def stage_fail_up(J, dp, beta):
    mu = iv.log(iv.mpf(beta)); dp = iv.mpf(mpf(dp)); tot = iv.mpf(0)
    for j in range(J + 1):
        tot += iv.mpf(math.comb(J, j)) * (1 - dp) ** j * dp ** (J - j) * min(pois_tail_up(mu, j), iv.mpf(1), key=lambda x: x.b)
    return tot

def check(N, L, r, beta, phasecost, want):
    Q, info = D.total(N, L, r, beta, phasecost)
    Ks = [r]
    while Ks[-1] * beta < N: Ks.append(Ks[-1] * beta)
    Ks.append(N)
    for i, (Kr, J, dp, c) in enumerate(info):
        K, Kup = Ks[i], Ks[i + 1]
        l = (c // J - 1) // phasecost
        assert J * (l * phasecost + 1) == c
        w = iv.mpf(K) / N
        if l == 0:
            assert (w - (1 - iv.mpf(mpf(dp)))).a >= 0
        else:
            need = acosh(iv.mpf(mpf(dp)) ** -0.5) / acosh((1 - w) ** -0.5)
            assert (2 * l + 1 - need).a >= 0, (L, i)
        p = stage_fail_up(J, dp, iv.mpf(Kup) / K)
        bound = iv.exp(-iv.mpf(L)) / 2 ** (i + 1)
        assert (bound - p).a >= 0, (L, i, p, bound)
    val = Q / math.sqrt(N * L)
    assert val <= want, (val, want)
    return val

if __name__ == "__main__":
    N = 10 ** 10
    rows = {1: [(20, 10, 64, 2.88), (50, 24, 64, 2.42), (100, 48, 64, 2.20), (400, 191, 256, 1.94), (1000, 318, 256, 1.81)],
            2: [(20, 19, 64, 4.23), (50, 48, 64, 3.50), (100, 95, 64, 3.17), (400, 382, 256, 2.77), (1000, 637, 256, 2.58)]}
    for pc, rs in rows.items():
        for L, r, beta, want in rs:
            print(f"calls per phase {pc}, L={L}: Q/sqrt(NL) = {check(N, L, r, beta, pc, want):.4f} <= {want}, all stages certified")
    print("all certified")
