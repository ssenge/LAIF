"""Polynomial single-edge threshold of Theorem 4 (step (iv)), explicit constants and checks.
L_r = ceil((r+1)(1+ln(12(r+1)))), beta_r = 4 L_r, T_r^new = 4 e^2 r^2 beta_r/(1-e^-beta_r).
Case A (largest tail Poisson mean >= beta): (r+1) Pr[Poi(beta) < L] + (r+1) e^(1-L/(r+1)) <= 1/6.
Case B (all tail means < beta): exp(-ED/8) + r^(2M)/M! <= 1/6 with ED >= 2 e^2 r^2, M = ceil(ED/2).
Also checks #perms of M with at most r rows (LDS <= r) <= r^(2M) exactly for small M (hook lengths)."""
from math import exp, log, lgamma, e, ceil, factorial, comb
import sys

def L_r(r): return ceil((r + 1) * (1 + log(12 * (r + 1))))
def T_new(r):
    b = 4 * L_r(r)
    return 4 * e**2 * r**2 * b / (1 - exp(-b))
def T_old(r): return (2*r + 1) * (factorial(r + 1) * (e/(e - 1))**r * log(3) + 1)

def poisson_cdf_below(mu, L):  # Pr[Poi(mu) < L], exact
    return sum(exp(-mu + k*log(mu) - lgamma(k + 1)) for k in range(L))

def partitions(n, maxpart=None, maxlen=None):
    if maxpart is None: maxpart = n
    if n == 0: yield (); return
    if maxlen == 0: return
    for p in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - p, p, None if maxlen is None else maxlen - 1):
            yield (p,) + rest

def syt(shape):  # hook length formula
    n = sum(shape); h = 1
    conj = [sum(1 for x in shape if x > j) for j in range(shape[0])] if shape else []
    for i, row in enumerate(shape):
        for j in range(row): h *= (row - j - 1) + (conj[j] - i - 1) + 1
    return factorial(n) // h

def main():
    for r in range(2, 31):
        L = L_r(r); b = 4 * L
        a1 = (r + 1) * poisson_cdf_below(b, L); a2 = (r + 1) * exp(1 - L/(r + 1))
        assert a1 <= 1/12 and a2 <= 1/12 + 1e-12, (r, a1, a2)
        ED = 2 * e**2 * r**2; M = ceil(ED/2)
        b1 = exp(-ED/8); b2 = exp(2*M*log(r) - lgamma(M + 1))
        assert b1 + b2 <= 1/6, (r, b1, b2)
        # case B needs ED >= 2e^2 r^2 from N tau >= T: ED >= (N tau/2)(1-e^-b)/b
        assert abs(T_new(r)/2 * (1 - exp(-b))/b - ED) < 1e-6
        if r <= 10: print(r, L, round(T_old(r)), round(T_new(r)), round(min(T_old(r), T_new(r))))
    for r in (2, 3, 4):
        for M in range(1, 15):
            cnt = sum(syt(s)**2 for s in partitions(M, maxlen=r))
            assert cnt <= r**(2*M), (r, M)
            if M <= 7:  # brute force: LDS <= r over all permutations
                from itertools import permutations
                def lds(w):
                    best = []
                    for i in range(len(w)):
                        best.append(1 + max([best[j] for j in range(i) if w[j] > w[i]], default=0))
                    return max(best)
                assert cnt == sum(1 for w in permutations(range(M)) if lds(w) <= r), (r, M)
    print("ok")

if __name__ == "__main__":
    main()
