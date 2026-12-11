# Algebra of the static-grid lower bound (Theorem 7). With c <= 1, R >= D > 0 and
# T/r <= (R/c) (2 r R^2/(c D^2))^{r-1}, it follows that R >= (c/(2r)) D^{(2r-2)/(2r-1)} T^{1/(2r-1)}.
# Also: if R < D then T/r < (D/c)(2r/c)^{r-1}.
import math, random
random.seed(3)
for _ in range(300000):
    r = random.randint(1, 40); c = 10 ** random.uniform(-6, 0); D = 10 ** random.uniform(0, 8)
    lr = math.log(D) + random.uniform(0, 30)                      # log R, with R >= D
    # largest log T allowed by the hypothesis
    lT = math.log(r) + lr - math.log(c) + (r - 1) * (math.log(2 * r) + 2 * lr - math.log(c) - 2 * math.log(D))
    lT -= random.uniform(0, 5)
    target = math.log(c / (2 * r)) + (2 * r - 2) / (2 * r - 1) * math.log(D) + lT / (2 * r - 1)
    assert lr >= target - 1e-9, (r, c, D, lr, lT)
print("ok")
