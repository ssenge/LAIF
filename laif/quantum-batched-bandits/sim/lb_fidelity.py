# Constants of the r^{3/2} lower bound (fidelity version of Theorem 1).
# eps = 0.37, K >= 64, p = P(j* = j) >= 1/r, P(E') >= p (1 - eps - 4/K), c = eps sqrt(P(E'))/6.3,
# Delta = c K/s_{j-1} <= c, shift = asin(2 Delta)/2 <= 1.05 Delta, Q = 2 s_{j-1}/(K eps),
# Q * shift <= 2.1 c/eps = sqrt(P(E'))/3, sqrt(P'(E')) >= sqrt(P(E')) - Q*shift >= (2/3) sqrt(P(E')),
# regret >= Delta (s_j - s_{j-1})/2 * P'(E') >= K x/(365 r^{3/2}) with x = (T/K)^{1/r} >= 2.
import math
eps = 0.37
for r in range(1, 201):
    for K in [64, 65, 100, 1000, 10**6]:
        pE = (1 - eps - 4 / K) / r                     # lower bound on P(E')
        assert pE > 0
        c = eps * math.sqrt(pE) / 6.3
        D = c                                           # largest Delta (s_{j-1} >= K)
        assert D <= 0.25
        for d in [D, D / 2, D / 10, 1e-9]:
            assert math.asin(2 * d) / 2 <= 1.05 * d
        b = 2.1 * c / eps                               # bound on Q * shift
        assert abs(b - math.sqrt(pE) / 3) < 1e-12 and b <= math.asin(math.sqrt(pE))  # alpha >= Q shift
        pprime = (math.sqrt(pE) - b) ** 2
        assert pprime >= 4 * pE / 9 - 1e-15
        for x in [2, 2.5, 10, 1e3]:
            regret_over_Kx = c * (x - 1) / 2 * pprime / x   # Delta s_{j-1} = c K, s_j - s_{j-1} = s_{j-1}(x-1)
            assert regret_over_Kx >= 1 / (365 * r ** 1.5), (r, K, x, regret_over_Kx * 365 * r ** 1.5)
# the new bound beats K x/(302 r^2) for every r >= 2
for r in range(2, 10**4):
    assert 1 / (365 * r ** 1.5) > 1 / (302 * r ** 2)
print("ok")
