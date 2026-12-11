# Algebra of Theorem 5 (grid s_j = R*(R*/D)^{2(j-1)}, R* = D (T/D)^{1/(2r-1)}).
# Checks: s_r = T; y = s_j/s_{j-1} >= 2 for T >= 2^r D; R(D+R) >= kappa D^2 (y-1)/r^3 with R >= 0 implies
# R >= min(sqrt(kappa/4), kappa/4) R*/r^3 (kappa <= 1); the comparison with Theorem 3 at T = d^{r+1}.
import math, random
random.seed(5)
for _ in range(200000):
    r = random.randint(1, 60); D = 10 ** random.uniform(0, 9); kap = 10 ** random.uniform(-6, 0)
    lT = math.log(D) + r * math.log(2) + random.uniform(0, 60)
    lRs = math.log(D) + (lT - math.log(D)) / (2 * r - 1)
    assert abs((2 * r - 1) * lRs - (2 * r - 2) * math.log(D) - lT) < 1e-6 * max(1, lT)   # s_r = T
    ly = 2 * (lRs - math.log(D))
    assert ly >= math.log(2) - 1e-9
    K = kap * D * D * math.expm1(ly) / r ** 3
    R = (-D + math.sqrt(D * D + 4 * K)) / 2                                          # smallest R allowed
    assert R >= (1 - 1e-9) * min(math.sqrt(kap / 4), kap / 4) * math.exp(lRs) / r ** 3, (r, D, kap)
for r in range(2, 40):
    for ld in (5, 10, 20):
        lD = 1.5 * ld; lT = (r + 1) * ld                                                 # logs: d = e^ld, T = d^{r+1}
        new = lD * (2 * r - 2) / (2 * r - 1) + lT / (2 * r - 1)
        old = ld * (1 - 1 / r) + lT / r
        assert abs(new - old) < 1e-6 * old                                               # threshold T = d^{r+1}
print("ok")
