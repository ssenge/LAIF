"""Theorem V, part 4: the inequality alpha_n < 1/n^3 for 5 <= n <= 120 in exact fractions."""
from fractions import Fraction as F


def alpha(n):
    b, total = F(0), F(0)
    for k in range(2, n - 1):
        b = ((k-1)*(k-2)*b + F(1, k*(k-1))) / (2*n + (k+1)*(k-2))
        total += (n-k-1) * b
    return 2 * total / F(n*(n-2)*(n-3))


assert alpha(4) == F(1, 64)
assert all(alpha(n) < F(1, n**3) for n in range(5, 121))
print("alpha_n < 1/n^3 for n = 5, ..., 120")
