"""Exact bounds from equation (22) of PROOF_TWO_WEIGHTS.md."""
from fractions import Fraction

N = 1000
kept = flat = positive = 0
least_z = least_gap = None
for i in range(N):
    I = i + 1
    R0 = 1571*N - 640*i if i < 700 else 1400*N - 400*i
    p = N*N - I*I
    for j in range(i, N):
        J0 = j + 1
        M0 = I*I + J0*J0 - N*N
        if M0 < 0:
            continue
        kept += 1
        flat += (M0 == 0)
        assert j > 0
        Z0 = 214*(5*N*(N+j-I) - 2*M0) - 5*N*I*(N-i)
        assert Z0 > 0
        if least_z is None or Z0 < least_z[0]:
            least_z = Z0, i, j
        q = N*N - J0*J0
        E0 = ((214*N**6 - 31*p*p*N**2 - 20*p**3)*R0
              - (268*N**4 + 31*q*q)*N**3*j)
        if E0 > 0:
            positive += 1
            W0 = (N-J0)*Z0*N**7*j - 5*I*M0*E0
            assert W0 > 0
            # The margin denominator is 5*N**11*j.
            if least_gap is None or W0*least_gap[2] < least_gap[0]*j:
                least_gap = W0, i, j

assert (kept, flat, positive) == (107956, 3, 22654)
assert least_z == (30233636, 706, 707)
assert least_gap == (3359255030424637273469905571200000, 740, 740)
print("Retained, zero M0, positive E0", kept, flat, positive)
print("Minimum z", Fraction(least_z[0], 5*N**3), "at", least_z[1:])
print("Minimum margin", Fraction(least_gap[0], 5*N**11*least_gap[2]),
      "at", least_gap[1:])
