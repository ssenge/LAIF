"""Worst-case min finding with failure eps: fixed-point descent to count < r, then zero-error find-all.

Phase 1 (stages i=1..m, K_0 = N > K_1 > ... > K_m = r, ratio beta): stage i runs J_i steps; a step is a
fixed-point search [4] (promise: >= K_i items below the current reference y, failure dp_i) on all N
items, randomly relabelled (so a marked output is uniform among marked), then one comparison; move y to the
output if it is below y. Stage fails only if the count of items below y is still >= K_i at its end.
Dominating model: successes ~ Bin(J, 1-dp) independent of descents, count after j successes <= k0*prod U,
so P(fail) <= sum_j Bin(J,1-dp)(j) * P(Poisson(ln beta) >= j).
Phase 2: find-all (exact search runs, assumed counts r-1..1, crossing out) of the < r items below y; min.
Theorem 5 of README.md. Usage: python descent.py
"""
import math, numpy as np
from math import lgamma, log, exp

def lse(xs):
    m = max(xs); return m + log(sum(exp(x - m) for x in xs))

def log_pois_tail(mu, j):  # log P(Poisson(mu) >= j)
    if j <= 0: return 0.0
    terms = [-mu + t * log(mu) - lgamma(t + 1) for t in range(j, j + 400)] if mu > 0 else [-1e300]
    return min(0.0, lse(terms))

from scipy.stats import binom, poisson
from scipy.special import logsumexp
def log_stage_fail(J, dp, beta):
    j = np.arange(J + 1)
    return float(logsumexp(binom.logpmf(j, J, 1 - dp) + np.minimum(0.0, poisson.logsf(j - 1, log(beta)))))

def fp_queries(w, dp):
    """Fixed-point search [4]: failure <= dp for every marked fraction >= w with l queries, L=2l+1 >=
    arccosh(dp^-1/2)/arccosh((1-w)^-1/2)."""
    if w >= 1 - dp: return 0
    Lmin = math.acosh(dp ** -0.5) / math.acosh((1 - w) ** -0.5)
    l = max(0, math.ceil((Lmin - 1) / 2))
    return l

def fp_check(w, dp, l):  # simulate the 2-D fixed-point sequence, return max failure over lambda in [w,1]
    L = 2 * l + 1
    gam = 1 / math.cosh(math.acosh(dp ** -0.5) / L)
    alphas = [2 * math.atan2(1, math.tan(2 * math.pi * j / L) * math.sqrt(1 - gam ** 2)) for j in range(1, l + 1)]
    worst = 0.0
    for lam in np.linspace(w, 1, 400):
        s = np.array([math.sqrt(1 - lam), math.sqrt(lam)], complex)   # (unmarked, marked)
        psi = s.copy()
        for j in range(1, l + 1):
            a, b = alphas[j - 1], -alphas[l - j]
            psi[1] *= np.exp(1j * b)                                   # S_t(beta) on marked
            psi = psi + (np.exp(-1j * a) - 1) * s * np.vdot(s, psi)    # S_s(alpha) = I-(1-e^{-ia})|s><s|
        worst = max(worst, abs(psi[0]) ** 2)
    return worst

def exact_cost(n, a):  # exact search, README convention (m+1)
    if n <= 0 or a > n: return 0
    m = math.ceil(math.pi / (4 * math.asin(math.sqrt(a / n))) - 0.5)
    return m + 1 if m >= 1 else 1

def phase2(N, r):
    t = r - 1
    return sum(exact_cost(N - (t - a), a) for a in range(1, t + 1)) + t

def best_stage(N, K, beta, logeps, phasecost):
    best = None
    for dp in [10 ** (-x / 2) for x in range(1, 30)]:
        q = fp_queries(K / N, dp) * phasecost + 1
        lo, hi = 1, 1
        while log_stage_fail(hi, dp, beta) > logeps:
            hi *= 2
            if hi > 1 << 16: break
        else:
            while lo < hi:
                mid = (lo + hi) // 2
                if log_stage_fail(mid, dp, beta) <= logeps: hi = mid
                else: lo = mid + 1
            c = hi * q
            if best is None or c < best[0]: best = (c, dp, hi)
    return best

def total(N, L, r, beta, phasecost=1):
    Ks = [r]
    while Ks[-1] * beta < N: Ks.append(Ks[-1] * beta)
    Ks.append(N)   # K_0 = N
    m = len(Ks) - 1
    # failure split: last stage eps/2, the others eps/2^(1+i) so the sum is < eps
    cost = 0; info = []
    for i in range(m):
        K, Kup = Ks[i], Ks[i + 1]
        logeps = -L - (i + 1) * log(2)
        c, dp, J = best_stage(N, K, Kup / K, logeps, phasecost)
        cost += c; info.append((round(K), J, dp, c))
    return cost + phase2(N, r), info

if __name__ == "__main__":
    for w, dp in [(1e-3, 0.1), (1e-2, 1e-3), (0.05, 0.3)]:
        l = fp_queries(w, dp); f = fp_check(w, dp, l)
        assert f <= dp * (1 + 1e-9), (w, dp, l, f)
        print(f"fixed-point check w={w} dp={dp}: l={l}, max failure {f:.3g}")
    # MC sanity of the stage bound in the dominating model (moderate numbers)
    rng = np.random.default_rng(1)
    J, dp, beta, K = 6, 0.2, 8.0, 50
    fails = 0; T = 200000
    for _ in range(T):
        k = beta * K - 1
        for _ in range(J):
            if k >= K and rng.random() > dp: k = rng.integers(0, int(k))
        fails += k >= K
    print(f"stage MC fail {fails / T:.4f} <= bound {exp(log_stage_fail(J, dp, beta)):.4f}")
    assert fails / T <= exp(log_stage_fail(J, dp, beta)) + 3e-3
    print("asymptotic: min_rho 1/(4 sqrt rho)+(pi/2)sqrt rho =", math.sqrt(math.pi / 2), "; 2 queries/phase:", math.sqrt(math.pi))
    for phasecost in (1, 2):
        for N in [10 ** 8, 10 ** 10, 10 ** 12]:
            for L in [20, 50, 100, 400, 1000]:
                best = None
                rho0 = 1 / (2 * math.pi) if phasecost == 1 else 1 / math.pi
                for r in sorted({max(2, round(L * rho0 * s)) for s in (0.5, 0.7, 1, 1.4, 2, 3)}):
                    for beta in (4, 16, 64, 256):
                        Q, info = total(N, L, r, beta, phasecost)
                        if best is None or Q < best[0]: best = (Q, r, beta, info)
                Q, r, beta, info = best
                print(f"phase={phasecost} N={N:.0e} L={L}: Q/sqrt(NL)={Q / math.sqrt(N * L):.4f}  r={r} beta={beta} last stage J={info[0][1]} dp={info[0][2]:.2g}")
