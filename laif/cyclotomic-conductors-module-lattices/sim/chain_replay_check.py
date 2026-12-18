"""Asserts for the constants of the replay of Part 3 of [1] over the fields of the chain (Lemmas 35 to 47 of the README).
Light CPU: pure python / numpy."""
import math
from fractions import Fraction
import numpy as np
from math import gcd, lgamma, log, pi, sqrt, exp

# ---------- number theory helpers
def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def phi_tab(M):
    ph = list(range(M + 1))
    for p in range(2, M + 1):
        if ph[p] == p:
            for k in range(p, M + 1, p):
                ph[k] -= ph[k] // p
    return ph

M = 200000
PH = phi_tab(M)
omega = [0] * (M + 1)
for p in range(2, M + 1):
    if PH[p] == p - 1:
        for k in range(p, M + 1, p):
            omega[k] += 1

# (1) d <= 4 phi(d)^2 and d/phi(d) <= omega+1 for all d>=3
for d in range(3, M + 1):
    assert d <= 4 * PH[d] ** 2, d
    assert d * 1.0 <= PH[d] * (omega[d] + 1) + 1e-9, d
# (1b) chain length (prime factors with multiplicity) <= log2 c  <= 2 log2 n + 2
for c in range(3, 20000):
    big = sum(factor(c).values())
    assert big <= math.log2(c) + 1e-9
    assert math.log2(c) <= 2 * math.log2(PH[c]) + 2 + 1e-9
print("ok (1) d<=4phi^2, d/phi<=omega+1, chain length")

# (2) root discriminant: rd_K <= n, rd_F <= 2 N_F, c_F^2 in [1/N, 2] (Lemma 4(a)), via formula
def rdK(c):
    r = 0.0
    for p, e in factor(c).items():
        r += (e - 1.0 / (p - 1)) * log(p)
    return exp(r)
for c in range(3, 20001):
    if c % 4 == 2:
        continue
    n = PH[c]
    assert rdK(c) <= n * (1 + 1e-12), c
print("ok (2) rd_K <= n for c<=20000")

# (3) T >= g/3 : T >= (3 d^2/(10 r')) (c'/c)^2 g, (c'/c)^2 >= r'/(2 N_F), d >= 2 N_F
for d in range(3, 20001):
    if d % 4 == 2:
        continue
    NF = PH[d] // 2
    assert d >= 2 * NF
    lb = 3 * d * d / (10 * 1) * (1.0 / (2 * NF))   # r' cancels
    assert lb >= 0.6 * NF * 1.0 - 1e-9 and lb >= 1 / 3
print("ok (3) T >= 0.6 N_F g >= g/3 (Theorem 3 chain)")
# Theorem 15: (c'/c)^2 >= r'/p, d=p:  3 p^2/(10 r') * r'/p = 0.3 p >= 1/3
for p in range(5, 2000):
    if all(p % q for q in range(2, int(p ** .5) + 1)):
        assert 0.3 * p >= 1 / 3
print("ok (3b) Theorem 15 form lower bound")

# (4) Lemma 8 constants
assert 2 * sqrt(2) / sqrt(pi) < 1.6
for N in range(1, 4000):
    x = N / 2
    assert lgamma(x + 1) <= x * log(x + 1) + 1e-12            # Gamma(x+1) <= (x+1)^x
# N=1: sum over coset <= bound; N=2 with form a^2+2b^2
def coset_sum_Z(w, s, R=60):
    return sum(exp(-pi * (k + w) ** 2 / s ** 2) for k in range(-R, R + 1))
for s in (1, 1.5, 3, 10):
    for w in np.linspace(0, 1, 21):
        bound = exp(pi / (4 * s * s)) * (1.6 * s * sqrt(1.5))   # N=1
        assert coset_sum_Z(w, s) <= bound
        # N=2, O=Z[sqrt2]: tr(x^2) = a^2 + 2 b^2 ; (N/2+1)^{1/2}=sqrt2
        S2 = sum(exp(-pi * ((a + w) ** 2 + 2 * (b + 0.37) ** 2) / s ** 2)
                 for a in range(-40, 41) for b in range(-30, 31))
        assert S2 <= exp(pi / (4 * s * s)) * (1.6 * s * sqrt(2)) ** 2 + 1e-12
print("ok (4) Lemma 8")

# (5) Lemma 22.9 constants: base = (2.56 sqrt2 * 4) (N/2+1) gamma^2 B e^{-2k}; 7.24(N+2)
assert 7.24 < 2.56 * sqrt(2) * 4 / 2 < 7.25
assert 2.56 * sqrt(2) * 4 <= 14.5
# probability <= (3/2) e^{pi/2} base^N <= 1/8  iff base <= 1/(12 e^{pi/2}) (N>=1, base<=1)
thr = 1 / (12 * exp(pi / 2))
assert 0.0173 < thr < 0.0174
# kappa'' : e^{2k''} >= 8 n r'^2 e^{2k}  => k'' >= k + 1/2 ln n + ln r' + 1.0397
assert 0.5 * log(8) >= 1.0397 and 0.5 * log(8) >= 1
print("ok (5) 22.9 constants; threshold", thr)

# (6) Prop 19.7 additive constants
add3 = 2 * log(80) + 0.5 * log(2) + max(log(8 * N) / N for N in range(1, 10000))
assert add3 <= 12 and add3 > 11.1, add3
for p in range(5, 5000):
    # Theorem 15: ln(4 N c_F^2)/N <= ln(4p)/N <= ln(4p)
    assert 2 * log(80) + 0.5 * log(2) + log(4 * p) <= 10.6 + log(p)
print("ok (6) Prop 19.7 additive constants", add3)

# (7) Lemma 22.1 rounding
assert 2 ** -4 + 2 ** -8 <= 1 / 8
assert 1 - 1 / 8 >= 2 / 3 and 1 + 1 / 8 <= 3 / 2

# (8) Gram matrix of the Z-basis theta_0=1, theta_j (Theorem 3 chain): compare Ramanujan trace with numerics
def gram_theta(c):
    n = PH[c]; N = n // 2
    ang = [2 * pi * a / c for a in range(1, c) if gcd(a, c) == 1 and a < c / 2 + 1e-9]
    ang = ang[:N] if len(ang) >= N else ang
    # places v: theta_1 -> 2cos(2 pi a/c), a in (Z/c)^*/{+-1}
    A = [a for a in range(1, c) if gcd(a, c) == 1 and a <= c // 2]
    assert len(A) == N
    B = np.array([[1.0 if j == 0 else 2 * math.cos(2 * pi * a * j / c) for j in range(N)] for a in A])
    G = B.T @ B / N
    return B, G
def mu(n):
    f = factor(n)
    if any(e > 1 for e in f.values()):
        return 0
    return (-1) ** len(f)
for c in (7, 9, 15, 16, 21, 24, 27, 35, 45, 60, 63, 105):
    n = PH[c]; N = n // 2
    B, G = gram_theta(c)
    # trace formula tr(theta_m) = 2 mu(u)/phi(u), u = c/gcd(m,c), m != 0 mod c
    def trth(m):
        m = abs(m)
        if m == 0:
            return 1.0           # theta_0 = 1
        u = c // gcd(m, c)
        if u == 1:
            return 2.0
        return 2 * mu(u) / PH[u]
    for i in range(N):
        for j in range(N):
            if i == 0 or j == 0:
                ex = trth(i + j)  # theta_0 theta_j = theta_j
                if i == 0 and j == 0:
                    ex = 1.0
            elif i == j:
                ex = trth(2 * i) + 2.0
            else:
                ex = trth(i + j) + trth(abs(i - j))
            assert abs(ex - G[i, j]) < 1e-9, (c, i, j, ex, G[i, j])
    lam = np.linalg.eigvalsh(G)
    # det Gamma = |Delta|/N^N >= N^-N ; lam_max <= tr <= 4N  => lam_min >= N^-N (4N)^-(N-1)
    assert lam[-1] <= 4 * N + 1e-9
    assert lam[0] >= N ** (-N) * (4 * N) ** (-(N - 1)) * 0.999
print("ok (8) theta basis Gram = Ramanujan formula; lam_min lower bound")

# (9) Gaussian periods: Gram p I - f J, dual basis, ratios
def is_prime(p):
    return p > 1 and all(p % q for q in range(2, int(p ** .5) + 1))
def prim_root(p):
    f = factor(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in f):
            return g
for p in [q for q in range(5, 260) if is_prime(q)]:
    n = p - 1; N = n // 2
    g = prim_root(p)
    for NF in [d for d in range(1, N + 1) if N % d == 0]:
        f = n // NF
        # H = subgroup of index NF; periods eta_i = sum_{h in H} zeta^{g^i h}
        H = [pow(g, NF * k, p) for k in range(f)]
        assert (p - 1) in H            # -1 in H since F subset E
        def trK(a):
            return p - 1 if a % p == 0 else -1
        Gm = [[0] * NF for _ in range(NF)]
        for i in range(NF):
            for j in range(NF):
                s = sum(trK(pow(g, i, p) * h + pow(g, j, p) * h2) for h in H for h2 in H)
                assert s % f == 0
                Gm[i][j] = s // f      # Tr_{F/Q}(eta_i eta_j)
                assert Gm[i][j] == (p if i == j else 0) - f, (p, NF, i, j)
        # eigenvalue p - f*NF = 1, det = p^(NF-1)
        assert p - f * NF == 1
        # c_F^2 = p^{1-1/NF}/NF <= p/NF ; ratio (c_F'/c_F)^2 = r' p^{1/NF - 1/NF'}
        for NFp in [d for d in range(1, NF + 1) if NF % d == 0 and d < NF]:
            r1 = NF // NFp
            val = r1 * p ** (1 / NF - 1 / NFp)
            assert r1 / p <= val <= r1 + 1e-12
        # inverse Gram (1/N-normalised trace): (pI-fJ)^-1 = (I + fJ)/p
        A = np.array(Gm, dtype=float)
        inv = (np.eye(NF) + f * np.ones((NF, NF))) / p
        assert np.allclose(A @ inv, np.eye(NF))
print("ok (9) Gaussian periods (Lemma 16) for primes < 260")

# (10) Cor 13.2 / Theorem B constants with nu_c
kap = lambda r: 1 + 1 / (30 * r)
for r in list(range(1, 3000)) + [10 ** 4, 10 ** 6]:
    assert (sqrt(r) + 6.97) * (sqrt(r) + 3.17) * (1 + 1 / (2 * r)) * (1 + 1 / (30 * r)) <= (sqrt(r) + 7) ** 2
    assert 0.49 < 0.5 * kap(r) ** -0.5            # Step 5 of Theorem B(c)
    assert kap(r) ** 0.5 < 1 / 0.98
# J=1 decoder: j>=1, nu in (0,1]
for j in range(1, 80):
    for nu in np.linspace(0.01, 1, 100):
        assert 2 ** ((j - 1) / 2) >= nu ** (j - 1) - 1e-15
        # nd(D) <= 2^{(j+1)/(2j)} rho nu^{-1/j} <= 2 rho/nu
        assert 2 ** ((j + 1) / (2 * j)) * nu ** (-1 / j) <= 2 / nu + 1e-12
# second CVP bound: nu^2/4 + Phi^2/nu^2 <= 1/4 + Phi^2/nu^2 ; first: 4Phi^2/nu^4
print("ok (10) Theorem B constants")

# (11) Linnik search: least prime l = 1 mod c, empirical exponent
mx = 0
for c in range(3, 6000):
    if c % 4 == 2:
        continue
    l = c + 1
    while not is_prime(l):
        l += c
    mx = max(mx, log(l) / log(c))
assert mx < 3.5
print("ok (11) least prime 1 mod c below c^%.2f for c<6000 (empirical, proof cites Linnik)" % mx)
assert log(2) > 2 / 3        # 2 eta_U = 2/(3N) < varpi = ln(l)/N for every l>=2
assert 3 / 16 <= 0.75 * (1 / 3)     # 3/(16N) <= (3/4) eta_U

# (12) recursion unrolling: T_i <= 2 X^{c(c+1)} (1+T_{i-1}) => T_L <= (4 X^{c(c+1)})^L  (X>=2)
X = 7.0; cc = 3
T = 1.0
for i in range(1, 12):
    T = X ** (cc * (cc + 1)) * (1 + T)
    assert T <= (2 * X ** (cc * (cc + 1))) ** i * 2 ** 0 * 1.0000001 or T <= (4 * X ** (cc * (cc + 1))) ** i
print("ok (12) recursion")

# (13) a_0 bookkeeping: e^{2k''} < 16 n r'^2 e^{2k}; T <= d^2/(2 r'^2) a ... => 8e d^2 n e^{4 C_c r'^2} Th0^4
# symbolic: d^2/(2 r'^2) * e * 16 n r'^2 = 8 e d^2 n
assert abs(Fraction(1, 2) * 16 - 8) == 0
# (14) Lemma 19.2 scaling: Tr(S~^-1 b) with b = d^2 tr(phi), S~ = (d^2/4) S : 4 Tr(S^-1 phi) <= 2^-4
for d in (3, 5, 7, 12, 105):
    w = d * d / 4
    assert abs(4 * w * (2 ** -6 / w) - 2 ** -4) < 1e-15           # 22.9 gaussian mass
    assert abs(w * (2 ** -7 / w + 2 ** -8 / w) - (2 ** -7 + 2 ** -8)) < 1e-15 and 2 ** -7 + 2 ** -8 < 2 ** -6
    assert abs(4 * w * (2 ** -7 / w + 2 / (2 ** 8 * w)) - 2 ** -4) < 1e-15  # Gaussian mass step of Lemma 22.9
print("all checks passed")

# (15) Prop 19.7 additive constant with lambda_F = d*gamma_F/(2 sqrt2): need
#  2 ln 80 + 1/2 ln2 + ln(4 N gamma^2)/N <= 12 + ln(gamma^2/2)
for N in range(1, 3000):
    assert 2 * log(80) + 0.5 * log(2) + log(4 * N * 2) / N <= 12 + log(2 / 2)          # Theorem 3, gamma^2 = 2
for p in range(5, 4000):
    if not is_prime(p):
        continue
    for N in [d for d in range(1, (p - 1) // 2 + 1) if ((p - 1) // 2) % d == 0]:
        g2 = p / N
        assert 2 * log(80) + 0.5 * log(2) + log(4 * N * g2) / N <= 12 + log(g2 / 2) + 1e-12, (p, N)
# (16) sum over coset: e^{pi/(4 s^2)} <= e^{pi/4} for s>=1; (3/2)e^{pi/2}: two coset sums
assert exp(pi / 4) < 2.2
# (17) monotonicity Theta0^{F'}(N') <= Theta0^F(N) in Theorem 15: lambda_F N_F = p^{3/2}/(2 sqrt2) * sqrt(N_F) * ... increasing
for p in (101, 701, 821):
    prev = 0
    for N in [d for d in range(1, (p - 1) // 2 + 1) if ((p - 1) // 2) % d == 0]:
        lam = p * sqrt(p / N) / (2 * sqrt(2))
        val = lam * 17 * N * sqrt(log(2 * N * N))
        assert val >= prev
        prev = val
print("all checks passed (extended)")
