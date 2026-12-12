"""Assert phi_j(0)^2 = (2j+1)/N prod_{i<=j}(N+i)/(N-i) exactly for several N, and compare the sandwich
(1/2)ln K_d <= G <= (1/2)ln(N K_d) with LP values of G."""
import sys, math
from fractions import Fraction as F
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from gram_closed import orth_vals
def closed(N, j):
    v = F(2 * j + 1, N)
    for i in range(1, j + 1): v *= F(N + i, N - i)
    return v
for N in (5, 7, 10, 13, 16):
    vals = orth_vals(N, N - 1)
    assert all(vals[j] == closed(N, j) for j in range(N)), N
print("closed form exact for N in 5,7,10,13,16, all j<N")
def lnK(N, d):
    t = [math.log(2 * j + 1) - math.log(N) + sum(math.log((N + i) / (N - i)) for i in range(1, j + 1)) for j in range(d + 1)]
    M = max(t); return M + math.log(sum(math.exp(x - M) for x in t))
for N, d, G in [(1600, 200, 14.672495612962523), (6400, 960, 75.21233014813554), (400, 80, 10.041606898563746)]:
    lo, hi = 0.5 * lnK(N, d), 0.5 * (lnK(N, d) + math.log(N))
    assert lo <= G <= hi, (N, d, lo, G, hi)
    print(N, d, "lo", round(lo, 3), "G", round(G, 3), "hi", round(hi, 3))
