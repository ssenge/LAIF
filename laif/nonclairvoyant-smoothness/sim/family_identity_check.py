"""Check cost - c OPT - K eta = -K T - (K (n-1) + c - 1)(L - L0) on the family [L, 1^{n-1}], L >= L0, n > R (floating point, c and K irrational)."""
import random
random.seed(3); worst = 0.0
for _ in range(2000):
    R = random.uniform(2.05, 12); n = random.randint(int(R) + 1, 400)
    c = R * (1 - (1 - (R + 2) / R**2) ** (R / (R + 2))); K = (R - c) / (R - 2)
    T = R * n * (n - 1) / (2 * (n - R)); L0 = T - (n - 1); L = L0 + random.uniform(0, 3 * n)
    if L <= 1: continue
    cost = (n - 1) * T + L + n - 1; opt = n * (n - 1) / 2 + n - 1 + L; eta = (n - 1) * (L - 1)
    lhs = cost - c * opt - K * eta; rhs = -K * T - (K * (n - 1) + c - 1) * (L - L0)
    worst = max(worst, abs(lhs - rhs) / max(1.0, abs(lhs)))
    assert lhs < 0
print("identity holds on 2000 random (R, n, L); max relative deviation", worst)
