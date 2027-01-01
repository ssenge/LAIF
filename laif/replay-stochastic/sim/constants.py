"""Exact checks of the numeric steps of the three theorems."""
import math
from fractions import Fraction as F
from itertools import product
# upper bound: sum of min(1, C(T,k) d^k/k!) <= e sqrt(dT) + 1/(e^2-1)
worst = 9
for d, T in product((1, 2, 3, 5, 10, 30), (1, 2, 3, 7, 20, 100, 1000)):
    if T < d: continue
    s, t = F(0), F(1)
    for k in range(1, T + 1):
        t = t * (T - k + 1) * d / (k * k); s += min(F(1), t)
    gap = math.e * math.sqrt(d * T) + 1 / (math.e ** 2 - 1) - float(s); assert gap > 0, (d, T); worst = min(worst, gap)
print("upper ok, smallest slack", round(worst, 3))
# chain game: the two counts are at least n/4, |Z| and median step, and the final constants
for d, n in product(range(1, 30), range(4, 200)):
    assert F(d*n*n - 2, 4*d*(n-2)) >= F(n, 4) and F(d*n*n - 1, 4*d*(n-2)) >= F(n, 4) and F(n-2, 2) >= F(n, 4) and F(n//4, 2) >= F(n, 16)
    for T in (d*n*n, d*n*n + 1):
        q = F(1, 2*d*(n-2)); R = -(-T // 2); assert (R-1)*q >= F(n, 4) and (T-R)*q >= F(n, 4)
for x in range(160, 100000): r = math.sqrt(x / 10); assert math.floor(r) >= .8 * r
assert F(1, 1024) * F(4, 5) == F(1, 1280) and (1 - 1/math.e) / 8 > 1/1280
print("lower ok")
