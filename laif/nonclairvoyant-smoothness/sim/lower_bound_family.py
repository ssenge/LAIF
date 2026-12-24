"""Exact closed form of MRC_R on [L, 1, ..., 1] and the resulting lower bound on any smoothness multiple.
cost = (n-1) T + L + n - 1, T = R n (n-1) / (2 (n-R)), valid for n > R and L > (n-1)(R n / (2 (n-R)) - 1).
OPT = n(n-1)/2 + n - 1 + L, eta = (L-1)(n-1)."""
from fractions import Fraction as F
import math
for R in [F(11, 5), F(3), F(5), F(10)]:
    c = float(R) * (1 - (1 - (float(R) + 2) / float(R) ** 2) ** (float(R) / (float(R) + 2)))
    Kst = (float(R) - c) / (float(R) - 2)
    out = []
    for n in [10**2, 10**3, 10**4, 10**5, 10**6]:
        N = F(n); T = R * N * (N - 1) / (2 * (N - R)); aT = T - (N - 1)
        L = aT + F(1, 1) + F(n) ** F(1, 2) if False else aT + 1 + int(math.sqrt(n))   # just above the regime boundary
        cost = (N - 1) * T + L + N - 1; opt = N * (N - 1) / 2 + N - 1 + L; eta = (L - 1) * (N - 1)
        out.append("n=1e%d f=%.5f" % (round(math.log10(n)), (float(cost) - c * float(opt)) / float(eta)))
    print("R=%s  K*=(R-c)/(R-2)=%.5f  " % (R, Kst), "  ".join(out))
