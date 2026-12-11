"""Generator of the Lean data of the certificate (python cert_lean.py 5 40 for CertData, 41 116 for CertData2); mirrors OneLocal/Certificate.lean exactly:
expT y n = sum_{k<=n} (-y)^k/k!,  erfT t n = sum_{k<=n} (-1)^k t^(2k+1)/(2^k k! (2k+1)),  S = 2506628/10^6,
rnd x = ceil(x 2^40)/2^40,  phiU a = rnd(expT(a^2/2, N)/S),  PhiU b = rnd(1/2 + erfT(b, N)/S),
cell (a,b): (2 PhiU b - 1)^(q-1) * 2 phiU a <= B;  tail: 2 phiU T <= B;
QAOA: c = (1-u^2)/(1+u^2), s = 2u/(1+u^2), wL = expT(2g^2, M+1), wU = expT(2g^2, M),
  IL = sum_{k odd <= q} C(q,k) c^(q-k) s^k (-1)^((k-1)/2) w_k (w_k = wL^k if sign +, wU^k if sign -),
  require 0 < c, 0 < s, 0 < wL, 0 < IL, q^2 B^2 < 4 g^2 IL^2."""
from fractions import Fraction as F
from math import comb, factorial, ceil
import numpy as np
from scipy.optimize import minimize
N, M, T, H = 32, 20, F(3), F(1, 512)
S = F(2506628, 10 ** 6)
def expT(y, n): return sum(F((-1) ** k) * y ** k / factorial(k) for k in range(n + 1))
def erfT(t, n): return sum(F((-1) ** k) * t ** (2 * k + 1) / (2 ** k * factorial(k) * (2 * k + 1)) for k in range(n + 1))
def rnd(x): return F(-((-x.numerator * 2 ** 40) // x.denominator), 2 ** 40)
cache = {}
def bounds(t):
    if t not in cache: cache[t] = (rnd(expT(t * t / 2, N) / S), rnd(F(1, 2) + erfT(t, N) / S))
    return cache[t]
def cell(q, a, b): return (2 * bounds(b)[1] - 1) ** (q - 1) * 2 * bounds(a)[0]
def IL(q, g, u):
    c = (1 - u * u) / (1 + u * u); s = 2 * u / (1 + u * u); y = 2 * g * g
    wL, wU = expT(y, M + 1), expT(y, M); assert 0 < c and 0 < s and 0 < wL <= wU
    return sum((-1) ** ((k - 1) // 2) * comb(q, k) * c ** (q - k) * s ** k * (wL ** k if (k - 1) % 4 == 0 else wU ** k)
               for k in range(1, q + 1, 2))
grid = [i * H for i in range(int(T / H) + 1)]
out = []
import sys
Q0, Q1 = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (5, 40)
for q in range(Q0, Q1 + 1):
    f = lambda x: -np.sqrt(2 / q) * x[0] * np.imag((np.cos(2 * x[1]) + 1j * np.exp(-2 * x[0] ** 2) * np.sin(2 * x[1])) ** q)
    r = min((minimize(f, [g, b], method="Nelder-Mead") for g in (0.5, 0.7) for b in (0.05, 0.1, 0.2)), key=lambda r: r.fun)
    g = F(round(r.x[0] * 1000), 1000); u = F(round(np.tan(r.x[1]) * 10000), 10000)
    il = IL(q, g, u); assert il > 0
    Bmax2 = 4 * g * g * il * il / (q * q)                  # need B^2 < Bmax2
    # B: largest 2^-20 dyadic with B^2 < Bmax2, then greedy cells under B
    B = F(int(float(Bmax2) ** 0.5 * 2 ** 20) - 1, 2 ** 20)
    while B * B >= Bmax2: B -= F(1, 2 ** 20)
    pts = [F(0)]; i = 0
    while i < len(grid) - 1:
        j = i + 1; assert cell(q, grid[i], grid[j]) <= B, (q, grid[i])
        step = 1
        while j + step < len(grid) and cell(q, grid[i], grid[j + step]) <= B: j += step; step *= 2
        while step > 1:
            step //= 2
            if j + step < len(grid) and cell(q, grid[i], grid[j + step]) <= B: j += step
        pts.append(grid[j]); i = j
    assert 2 * bounds(T)[0] <= B
    out.append((q, g, u, B, pts))
    print("q %2d cells %2d B %.6f" % (q, len(pts) - 1, float(B)), flush=True)
with open("CertData_%d_%d.lean.txt" % (Q0, Q1), "w") as fh:  # integers over fixed denominators 1000, 10000, 2^20, 512
    fh.write("/-- Certificate data for q = %d..%d: (q, 1000 g, 10000 u, 2^20 B, 512 * cell endpoints). -/\n" % (Q0, Q1))
    fh.write("def %s : List" % ("certData" if Q0 == 5 else "certData2") + " (ℕ × ℕ × ℕ × ℕ × List ℕ) := [\n")
    def nat(x, d): assert (x * d).denominator == 1; return "%d" % (x * d)
    fh.write(",\n".join("  (%d, %s, %s, %s, [%s])" % (q, nat(g, 1000), nat(u, 10000), nat(B, 2 ** 20), ", ".join(nat(p, 512) for p in pts))
                        for q, g, u, B, pts in out))
    fh.write("]\n")
print("total cells", sum(len(o[4]) - 1 for o in out), "distinct points", len(cache))
