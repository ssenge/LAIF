"""Checks the per-edge rejection bound for the product-of-pairs hard instance.

rho = diag(1 - delta, delta/(d-1), ..., delta/(d-1)); the optimal one-sided rank-r test on N copies
accepts with Pr[LDS(x) <= r], x ~ p^N (weak Schur sampling, rows = longest strictly decreasing subsequence).
Claims: (a) Pr[LDS(y) >= r] <= C(L, r)/r! for y uniform on [k]^L, k = d - 1;
        (b) Pr[LDS(x) >= r + 1] <= C(N, r) delta^r / r! <= (N delta)^r / (r!)^2.
"""
import itertools, math, random
from fractions import Fraction

def lds(w):  # longest strictly decreasing subsequence, patience sorting on negated values
    import bisect
    piles = []
    for a in w:
        v = -a
        i = bisect.bisect_left(piles, v)
        if i == len(piles): piles.append(v)
        else: piles[i] = v
    return len(piles)

# (a) exact enumeration
for k in range(2, 6):
    for L in range(1, 8):
        if k ** L > 200000: continue
        for r in range(1, min(L, k) + 1):
            cnt = sum(1 for y in itertools.product(range(k), repeat=L) if lds(y) >= r)
            assert Fraction(cnt, k ** L) <= Fraction(math.comb(L, r), math.factorial(r)), (k, L, r)
print("(a) Pr[LDS >= r] <= C(L,r)/r! exact for k<=5, L<=7: ok")

# (b) exact via conditioning on the number L of tail letters (letter 0 = dominant, removed)
def reject_exact(N, d, r, delta):
    k = d - 1
    tot = 0.0
    for L in range(0, N + 1):
        if L < r: continue
        if k ** L > 200000: return None
        cnt = sum(1 for y in itertools.product(range(k), repeat=L) if lds(y) >= r)
        tot += math.comb(N, L) * delta ** L * (1 - delta) ** (N - L) * cnt / k ** L
    return tot  # upper bound on Pr[LDS(x) >= r+1] (dominant letter adds at most 1)

worst = 0.0
for d, r in [(3, 2), (5, 2), (5, 3), (6, 3), (7, 4)]:
    for N in (4, 6, 8):
        for delta in (0.01, 0.05, 0.2):
            rej = reject_exact(N, d, r, delta)
            if rej is None: continue
            b1 = math.comb(N, r) * delta ** r / math.factorial(r)
            b2 = (N * delta) ** r / math.factorial(r) ** 2
            assert rej <= b1 * (1 + 1e-12) and b1 <= b2 * (1 + 1e-12), (d, r, N, delta, rej, b1)
            worst = max(worst, rej / b2)
print(f"(b) edge rejection <= (N delta)^r/(r!)^2: ok, max ratio {worst:.3f}")

# (c) Monte Carlo on the actual string x (dominant letter kept), larger N
random.seed(20261209)
for d, r, N, delta in [(5, 2, 60, 0.02), (7, 3, 80, 0.03), (9, 4, 100, 0.04)]:
    T = 40000
    rej = 0
    for _ in range(T):
        x = [0 if random.random() > delta else random.randint(1, d - 1) for _ in range(N)]
        rej += lds(x) >= r + 1
    est = rej / T
    b2 = (N * delta) ** r / math.factorial(r) ** 2
    assert est <= b2 + 4 * math.sqrt(b2 / T) + 1e-3, (d, r, N, delta, est, b2)
    print(f"(c) d={d} r={r} N={N} delta={delta}: MC reject {est:.4f} <= bound {b2:.4f}")

# (d) resulting lower bound vs the previous one (r >= 2 + log n regime) and vs sqrt n for constant r
for n in (10**3, 10**6):
    m = n - 1
    for r in (2, 3, 5, 60):
        ours = m ** (1 - 1 / r) * r * r / (4 * math.sqrt(2) * math.e ** 2)  # times 1/eps^2
        print(f"n={n} r={r}: lower bound {ours:.3g}/eps^2 copies, n^(1-1/r) r^2 form; sqrt(n r) = {math.sqrt(n*r):.3g}")
