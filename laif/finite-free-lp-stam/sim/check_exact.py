# The two counterexamples and the constants of the n <= 5 lemmas, in interval arithmetic.
from mpmath import iv, mpf
from fractions import Fraction as Fr
from itertools import permutations
from math import factorial
iv.dps = 50
def q(x): x = Fr(x); return iv.mpf(x.numerator) / x.denominator
def mul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return r
def poly(r):
    c = [Fr(1)]
    for x in r: c = mul(c, [Fr(1), -Fr(x)])
    return c
def conv(a, b):
    n = len(a) - 1; F = factorial
    return [sum(Fr(F(n-i) * F(n-k+i), F(n) * F(n-k)) * a[i] * b[k-i] for i in range(k+1)) for k in range(n+1)]
def ev(c, x):
    r = x * 0
    for a in c: r = r * x + q(a)
    return r
def der(c): n = len(c) - 1; return [a * (n - i) for i, a in enumerate(c[:-1])]
# coefficient formula against the permutation definition
a, b = [0, 1, 2, 5], [-1, 0, 3, 7]
s = [Fr(0)] * 5
for w in permutations(range(4)): s = [x + y / 24 for x, y in zip(s, poly([a[i] + b[w[i]] for i in range(4)]))]
assert s == conv(poly(a), poly(b))
def rootbox(c, lo, hi):
    f = lambda x: sum(a * x**(len(c)-1-i) for i, a in enumerate(c))
    lo, hi = Fr(lo), Fr(hi); assert f(lo) * f(hi) < 0
    for _ in range(150):
        m = (lo + hi) / 2
        if f(lo) * f(m) <= 0: hi = m
        else: lo = m
    return iv.mpf([q(lo).a, q(hi).b])
# 1. roots 0,1,2,3, p = 3/2: ||s||^{-2} superadditive?
f = poly([0, 1, 2, 3]); h = conv(f, f); print("h", [str(x) for x in h])
gr = [rootbox(h, lo, hi) for lo, hi in ((0, 2), (2, 3), (3, 4), (4, 6))]
p = q(Fr(3, 2))
sh = [abs(ev(der(der(h)), x) / (2 * ev(der(h), x))) for x in gr]
sf = [q(abs(sum(Fr(1, i - j) for j in range(4) if j != i))) for i in range(4)]
nh = sum(x**p for x in sh); nf = sum(x**p for x in sf)
print("scores h", sh, "\nneeded sqrt2*|s(h)| <= |s(f)|: p-th powers", iv.sqrt(2)**p * nh, nf)
d = iv.sqrt(2)**p * nh - nf; print("CONJ81_FAILS", d.a > 0, d)
d = nh**(-2) - 2 * nf**(-2); print("STAM_HOLDS_THERE", d.a > 0, d)
# 2. n = 12, p = 1.7, u = v = (1,..,1,-11); roots of h from the exact factorisation
n = 12; u = poly([1] * 11 + [-11]); h = conv(u, u)
assert h == mul(poly([2] * 10), [Fr(1), Fr(2 * n - 4), Fr((n - 2)**2 - n)])
def F(n, p): r = iv.sqrt(n); P = q(p); return (n-2) * iv.mpf(2)**P + (n-2-r)**P + (n-2+r)**P - 2*(n-1) - 2*iv.mpf(n-1)**P
print("F(12,1.7)", F(12, Fr(17, 10))); assert F(12, Fr(17, 10)).a > 0
print("F>0 at p=1.7 for n in", [m for m in range(4, 40) if F(m, Fr(17, 10)).a > 0][:5], "...; smallest n over p grid", min((m, str(Fr(k, 100))) for m in range(4, 14) for k in range(101, 200) if F(m, Fr(k, 100)).a > 0))
# 3. constants in Lemmas 3.2 to 3.4
def pi(x, k): return (x - k*x*x) / (1 + x*x)
def g(x, k): return (x - k) / (1 + x*x)
def cub(x, k): return x**3 + 3*k*x*x - 3*x - k
def M(k): return (iv.sqrt(1 + k*k) - k) / 2
D = lambda s: q(Fr(s))
k = 1 / iv.sqrt(2)
T = [cub(D('.83'), k) < 0, 3*M(k) < D('.7767'), k + g(D('.83'), k) > D('.779'), k + g(D(13), k) > D('.779'), D(13)/3 > D('4.3'), pi(D('4.3'), k) < -D('.45')]
k = D('3/4'); T += [cub(D('1.09'), k) < 0, pi(D('1.09'), k) < D('.091'), g(D('1.09'), k) > D('.0915'), g(D(10), k) > D('.0915'), pi(D('2.5'), k) < -D('.3')]
k = D('2/3'); T += [M(k) < D('.2677'), pi(D('2.5'), k) < -D('.22'), cub(D('1.13'), k) < 0, (1 + k*D('.92')) / (1 + D('.92')**2) > D('.8737'), pi(D('1.13'), k) < D('.1225'),
  3*D('.23') - 4*k*D('.23')**2 < k, (1 - k*D('2/9')) / (1 + D('2/9')**2) < D('.812'), D('.1263')*D('3.68') < D('1.0075')]
om = lambda y: (y*y + 4*y/3) / (1 + y*y)
T += [om(D('.92'))**2 > D('1.25'), om(D(10))**2 > D('1.25')]
print("LEMMA CONSTANTS", all(T), T)
