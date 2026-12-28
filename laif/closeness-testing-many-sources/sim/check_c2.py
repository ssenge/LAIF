"""Checks for PROOF.md: Lemma 2 and section 4, exact laws of sums of independent indicators (floats only in the final comparisons)."""
import math, random
from fractions import Fraction as Q
random.seed(3)
def pb(r):
    d = [Q(1)]
    for x in r:
        d = [(d[j] if j < len(d) else 0)*(1-x) + (d[j-1]*x if j else 0) for j in range(len(d)+1)]
    return d
def probs(n, kind):
    f = {0: lambda: Q(random.randint(0, 8), 8), 1: lambda: Q(random.choice([0, 1])), 2: lambda: Q(1, random.randint(2, 40))}[kind]
    return [f() for _ in range(n)]
for _ in range(120):
    x = probs(random.randint(1, 14), random.randrange(3)); y = probs(random.randint(1, 14), random.randrange(3)); L = random.randint(1, 9)
    A, B = pb(x), pb(y); h = sum(x)+sum(y); d0 = sum(x)-sum(y)
    phi = lambda s: Q(1) if s <= L else Q(L)/s
    lam = phi(h) if h else Q(1)
    law = [(n, m, a*b) for n, a in enumerate(A) for m, b in enumerate(B) if a*b]
    if h: assert sum(p/Q(1+n+m) for n, m, p in law) <= 1/h                                       # Lemma 2
    assert sum(p*(n+m-h)**4 for n, m, p in law) <= 3*h*h + h                                       # fourth moment
    c2 = sum(p*((n-m)*phi(n+m))**2 for n, m, p in law); assert c2 <= 7*lam**2*(h+d0**2)            # 4.2(a)
    for n in range(12):
        for m in range(12):
            s = n+m; inc = (n+1-m)*phi(s+1) - (n-m)*phi(s)
            assert abs(inc) <= 2*min(Q(1), Q(L, s+1))                                              # 4.2(b)
            assert abs(phi(s)-phi(h)) <= lam*abs(s-h)/max(s, L)                                    # 4.3
            assert abs((n-m)*phi(s)-(n-m)) <= max(s-L, 0)
assert 1910**.75 < 290 and 15275**(2/3)*4**(1/12) < 692 and 692*4**-.75 > 128
assert (14/450**2+27/450)/(.5-24/450)**2 < .302 and 1350*math.sqrt(2) < 1910 and 1350*math.sqrt(128) < 15275
assert 2/8+2*math.exp(-32) < .26 and 256**1.5/128*math.exp(-16) < .01 and 2.01**2/(4*.24) < 4.21 and 4*4.21 < 16.9
assert (16/math.e)**2 < 34.7 and 8/math.e < 2.95 and 32*(3+2/128)**2/8 < 36.5
print("all checks passed")
