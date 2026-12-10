# Round-elimination recursion of the r-round lower bound (scaled family, normalized x = K*Delta, e = E_bg[q_i]*Delta).
# Bound used for a [0,1]-valued trig polynomial of degree 2K with background average a (Lemmas 2' and 3'):
#   log G(theta*) <= 8.4 x - c0 * log(1/M),  M = max(sqrt(9.24 x a), 4.62 a)   (x = K*Delta)
# S = Pr[output i and light]: a = 10/n.  G_j = Pr[heavy at round j, light before]: degree 2K_{j-1}, a = e/x_j.
# Every term must be <= beta = 0.9/(r+1); then the round-1 allocation exceeds K_1, so e > x_1(e).
import numpy as np
from scipy.optimize import brentq
c0, r_max = 0.0728, 2
def logG(x, a):
    M = max(np.sqrt(9.24 * x * a), 4.62 * a)
    return 8.4 * x + c0 * np.log(M) if M < 1 else 8.4 * x
def largest_x(a, beta, hi):                    # largest x <= hi with logG(x, a) <= log beta
    f = lambda x: logG(x, a) - np.log(beta)
    if f(1e-12) > 0: return 0.0
    if f(hi) <= 0: return hi
    return brentq(f, 1e-12, hi)
def x1_of(e, logn, r):
    beta = 0.9 / (r + 1)
    # S term: a = 10/n is tiny; work with logs: log M = 0.5*log(9.24 x) + 0.5*log(10) - 0.5*logn
    f = lambda x: 8.4 * x + c0 * (0.5 * np.log(9.24 * x * 10) - 0.5 * logn) - np.log(beta)
    x = brentq(f, 1e-12, logn)                 # x_r
    for _ in range(r - 1):
        x = largest_x(e / x, beta, x)           # x_{j-1} from x_j
        if x == 0: break
    return x
def ilog(k, logn):                              # ilog^{(k)} n given log n
    v = logn
    for _ in range(k - 1): v = np.log(v)
    return v
for r in range(1, r_max + 1):
    for logn in [1e3, 1e6, 1e12, 1e50, 1e300]:
        if ilog(r, logn) <= 1: continue
        g = lambda e: e - x1_of(e, logn, r)
        estar = brentq(g, 1e-9, ilog(r, logn))  # fixed point: lower bound on e
        ratio = estar / ilog(r, logn)
        print(f"r={r} log n={logn:.0e} ilog^(r) n={ilog(r, logn):.3g} e*={estar:.4g} ratio={ratio:.4g}")
        assert estar > 0
        if logn == 1e300: assert ratio > 0.003, ratio   # asymptotic ratio ~ c0/(16.8) / ... approached
print("ok")
