from fractions import Fraction as F
from mrc import run
R = F(3)
def closed(n, L):
    N = F(n); T = R * N * (N - 1) / (2 * (N - R)); a = 1 - 2 * (N - R) / (R * N)
    assert L > a * T, "regime"
    return (n - 1) * T + L + n - 1
for n, L in [(20, 20), (20, 30), (40, 40), (80, 100), (160, 200)]:
    q = [F(L)] + [F(1)] * (n - 1)
    print(n, L, "sim", run(q, R) == closed(n, F(L)), float(run(q, R)), float(closed(n, F(L))))
