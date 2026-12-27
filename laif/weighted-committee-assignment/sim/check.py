"""Theorem A (rule for m = 3 on random inputs) and Theorem B (exhaustive, m = 3, 4, 5, N = 2..10), exact arithmetic."""
from fractions import Fraction as F
from itertools import combinations
import random
R = random.Random(1)
def column(d):                                   # random x with column sum 1 or 2, as a = d*x
    while True:
        q = R.choice([2, 3, 7, 24]); k = R.choice([1, 2]); x = [R.randint(0, q), R.randint(0, q)]; x.append(k*q - sum(x))
        if 0 <= x[2] <= q: R.shuffle(x); return k, [d*F(t, q) for t in x]
for run in range(3000):
    s = [F(0)]*3
    for _ in range(40):
        d = R.choice([F(1), F(R.randint(1, 12), 12)]); k, a = column(d); sg = 1 if k == 1 else -1
        p = [sg*s[i] - (a[i] if k == 1 else d - a[i]) for i in range(3)]          # k = 2 by negation
        low = [i for i in range(3) if p[i] < -1]; assert len(low) <= 1
        j = low[0] if low else min(range(3), key=lambda i: p[i])
        s = [sg*(p[i] + (d if i == j else 0)) for i in range(3)]
        assert sum(s) == 0 and max(map(abs, s)) <= 1
print('Theorem A: 3000 runs of 40 columns ok')
for m in (3, 4, 5):
    for N in range(2, 11):
        S = {(0,)*m}; z = (0,)*(m-3)
        for _ in range(N-1):
            for a, k in (((N-1, 1, N) + z, 2), ((0, N-1, 1) + z, 1)):
                S = {r for s in S for T in combinations(range(m), k) for r in [tuple(s[i] - a[i] + N*(i in T) for i in range(m))] if max(map(abs, r)) < N-1}
        assert not S
print('Theorem B: m = 3, 4, 5 and N = 2..10 ok')
