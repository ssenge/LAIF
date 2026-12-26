"""Table for the free-order rule with one sample per label (n = 2, ratio 7/9), standard library only.
Rule: open the label with the smaller sample with probability 2/3; accept the first value iff it exceeds both samples.
For each word of the four values (top to bottom) and each cut c (c values above t) the entry is 36 times the average,
over the choices of the online value of each label, of Pr(reward > t) - (7/9) * 1{max > t}."""
from fractions import Fraction as F
from itertools import combinations
rho = F(7, 9)
expected = {'0011': [0, 4, 2, 5, 8], '0101': [0, -2, 0, 5, 8], '0110': [0, 1, 0, -4, 8]}
swap = lambda w: ''.join('10'[int(a)] for a in w)
for s in combinations(range(4), 2):
    u = ''.join('1' if i in s else '0' for i in range(4))
    P = [[i for i in range(4) if u[i] == c] for c in '01']
    d = [F(0)] * 5
    for x in P[0]:
        for y in P[1]:
            s0 = [i for i in P[0] if i != x][0]
            s1 = [i for i in P[1] if i != y][0]
            lam = F(1, 3) if s0 < s1 else F(2, 3)      # probability of opening label 0 (a smaller index is a larger value)
            zx = lam if x < min(s0, s1) else 0         # open label 0 and accept x
            zy = 1 - lam if y < min(s0, s1) else 0     # open label 1 and accept y
            for c in range(5):
                d[c] += (zx + 1 - lam - zy) * (x < c) + (zy + lam - zx) * (y < c) - rho * (x < c or y < c)
    row = [36 * a / 4 for a in d]
    assert row == expected.get(u, expected.get(swap(u)))
    print(u, [str(a) for a in row])
