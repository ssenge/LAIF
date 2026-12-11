# Algebra of the cap lower bound (Theorem 5). From R (D + R) >= kappa D^2 (x - 1)/r^3 with x >= 1 + 2 r^3/kappa
# it follows that R >= D sqrt(kappa (x - 1)/2)/r^{3/2}; and with x = (T/D)^{1/r}, D = d^{3/2}, this bound
# exceeds d^{1-1/r} T^{1/r} (up to constants and powers of r) exactly when T <= d^{r + 1/2}.
import math, random
random.seed(1)
for _ in range(200000):
    D = 10 ** random.uniform(0, 6); r = random.randint(1, 30); kappa = 10 ** random.uniform(-4, 0)
    x = 1 + 2 * r**3 / kappa * 10 ** random.uniform(0, 4)
    rhs = kappa * D * D * (x - 1) / r**3
    R = (-D + math.sqrt(D * D + 4 * rhs)) / 2              # smallest R with R (D + R) >= rhs
    assert R >= D * math.sqrt(kappa * (x - 1) / 2) / r**1.5 * (1 - 1e-9), (D, r, kappa, x)
for _ in range(100000):
    d = 10 ** random.uniform(0.5, 4); r = random.randint(1, 20); T = 10 ** random.uniform(1, 60)
    D = d ** 1.5
    cap = D * (T / D) ** (1 / (2 * r)); emb = d ** (1 - 1 / r) * T ** (1 / r)
    edge = d ** (r + 0.5)
    if abs(math.log(T / edge)) > 1e-6:
        assert (cap >= emb) == (T <= edge), (d, r, T)
print("ok")
