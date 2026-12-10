# Checks the constants of the lower bound (Theorem 1) on a grid of r, K, T:
# with c = 1/(40r), K >= 16r, T >= 2^r K, the success factor 1/r - 4/K - 8.8c is >= 0.53/r,
# Delta_j = cK/s_{j-1} <= 1/40, the angle shift is <= 1.1 Delta_j, and the regret bound
# Delta_j (s_j - s_{j-1})/2 * factor is >= K^{1-1/r} T^{1/r} / (302 r^2) for every j.
import math
for r in range(1, 31):
    c = 1 / (40 * r)
    for K in [16 * r, 16 * r + 1, 100 * r, 10**6]:
        for e in [0, 0.5, 3, 20]:
            T = K * 2 ** r * 10 ** e
            f = 1 / r - 4 / K - 8.8 * c
            assert f >= 0.53 / r - 1e-12
            s = [K * (T / K) ** (j / r) for j in range(r + 1)]
            for j in range(1, r + 1):
                D = c * K / s[j - 1]
                assert D <= 1 / 40 + 1e-15
                shift = math.asin(2 * D) / 2      # sin^2(pi/4 + shift) = 1/2 + D, exact form avoids rounding
                assert shift <= 1.1 * D
                R = D * (s[j] - s[j - 1]) / 2 * f
                assert R >= K ** (1 - 1 / r) * T ** (1 / r) / (302 * r * r) * (1 - 1e-9)
print("ok")
