"""Exact evaluation of an instance given by a set function v (Section 7 of proof.md).  Standard library, fractions only.
usage: python evaluate.py inst_C5.json 79068/100000        python evaluate.py inst_C6.json 78341/100000
The file lists v(A) for A = 0,...,2^n-1; bit i of A stands for variable i.  The program checks that v is monotone with v(empty)=0 and
v(all)=1, computes the limit ratio 1/E(v), builds the finite laws with rare probability d = 10^-7, and computes their exact ratio:
the best value over all n! orders by backward induction, divided by E max."""
import json, sys
from fractions import Fraction as F
from itertools import permutations
from setfn import pieces, emax

v = [F(x) for x in json.load(open(sys.argv[1]))]; claim = F(sys.argv[2]); d = F(1, 10**7)
n = len(v).bit_length()-1
assert len(v) == 1 << n and v[0] == 0 and v[-1] == 1
assert all(v[A] <= v[A | 1 << i] for A in range(1 << n) for i in range(n))
laws = []
for i in range(n):
    h, r = pieces(v, i, n)
    slopes = [(b[1]-a[1])/(b[0]-a[0]) for a, b in zip(h, h[1:])]
    assert all(0 <= s <= 1 for s in slopes) and all(s <= t for s, t in zip(slopes, slopes[1:]))
    law = {}; prev = F(0)
    for (x, _), s in zip(h, slopes+[F(1)]):                # atom of Z_i at x: jump of T_i'
        law[x] = law.get(x, 0)+(1-d)*(s-prev); prev = s
    big = 1+r/d; law[big] = law.get(big, 0)+d
    law = {x: p for x, p in law.items() if p}
    assert sum(law.values()) == 1 and all(p > 0 and x >= 0 for x, p in law.items())
    laws.append(law)

def order_value(o):                                        # first to last; backward induction from 0
    c = F(0)
    for i in reversed(o): c = sum(p*max(x, c) for x, p in laws[i].items())
    return c

best = max(order_value(o) for o in permutations(range(n)))
points = sorted({x for law in laws for x in law}); mean = before = F(0)
for x in points:
    now = F(1)
    for law in laws: now *= sum(p for y, p in law.items() if y <= x)
    mean += x*(now-before); before = now
assert before == 1
ratio = best/mean; limit = 1/emax(v, n)
print(sys.argv[1], 'n =', n, 'limit ratio 1/E(v) = %.10f' % float(limit), 'finite laws: ratio = %.10f' % float(ratio))
assert limit < claim and ratio < claim
print('VERIFIED: C_%d <= ratio of the finite laws < %s' % (n, sys.argv[2]))
