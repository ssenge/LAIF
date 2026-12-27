"""Random tests of Theorems B to E and Corollary G (PROOFS.md) and Theorems 3 to 5 (FACTOR_THREE.md), python-flint. Zeros are isolated with certified balls:
a ball that meets the real axis and is disjoint from the others holds a real zero, as the coefficients are real."""
import random
from flint import arb, acb, acb_poly, ctx
ctx.prec = 600
random.seed(27)

def binom(x, k):                      # binom(x,k), real x
    r = arb(1)
    for i in range(k): r = r*(arb(x)-i)/(i+1)
    return r

def real_rooted(c):
    c = [acb(x.mid()) for x in c]
    return all(z.imag.contains(0) for z in acb_poly(c).roots())

def power(a, p): return [(x.log()*arb(p)).exp() for x in a]

def product(roots):
    f = [arb(1)]
    for r in roots: f = [(f[i]*r if i < len(f) else arb(0))+(f[i-1] if i else arb(0)) for i in range(len(f)+1)]
    return f

def jacobi(n):
    a, g = random.uniform(-.5, 4), random.uniform(-.5, 4)
    return [binom(n+a, n-k)*binom(n+g, k) for k in range(n+1)]
def laguerre(n):
    a = random.uniform(-.5, 4)
    return [binom(n+a, n-k)/arb(k+1).gamma() for k in range(n+1)]
def linear(n):
    K = [1+random.expovariate(1) for _ in range(random.randint(0, 4))]; L = [1+random.expovariate(1) for _ in range(random.randint(0, 4))]
    out = []
    for j in range(n+1):
        x = binom(n, j)
        for k in K: x = x*(j+arb(k))
        for k in L: x = x*(n-j+arb(k))
        out.append(x)
    return out
def one(n): return product([arb(1)]*(n-1)+[arb(10)**random.uniform(-4, 4)])
def two(n):
    b = (2*n+1)/3; c = arb(b)**random.uniform(-1, 1)
    return product([arb(1)]*(n-2)+[c, c])
def factor3(n): return product([arb(3)**random.choice([0, 1, random.random()]) for _ in range(n)])
def cluster2(n):
    k = random.randint(1, n-1); m = n-k; lo = min(1, k/(m+1))
    return product([arb(1)]*m+[arb(random.uniform(lo, 1))]*k)
def dominant(n):
    c0 = random.uniform(.8, 1); m = int(18.6/c0)+1
    return product([arb(1)]*m+[arb(random.uniform(c0, 1))])
def gamma_seq(n):                     # Theorem B, partial sums in [1,2]
    c, s, S = random.uniform(-.5, 1), [], 0
    for i in range(random.randint(1, 4)):
        T = random.uniform(1, 2); s.append((c, T-S)); S = T; c += random.expovariate(1)+1e-3
    out = []
    for k in range(n+1):
        x = binom(n, k)
        for ci, si in s: x = x*((arb(k+1)+arb(ci)).gamma().log()*arb(-si)).exp()
        out.append(x)
    return out

N = 30
for name, fam, powered in (("C Jacobi", jacobi, 1), ("C Laguerre", laguerre, 1), ("D", linear, 1), ("E", one, 1), ("G", two, 1), ("3", factor3, 1), ("4", cluster2, 1), ("5", dominant, 1), ("B", gamma_seq, 0)):
    for _ in range(N):
        n = random.randint(3, 24); p = random.choice([2.001, random.uniform(2, 3), random.uniform(2, 6)])
        a = fam(n)
        assert real_rooted(power(a, p) if powered else a), (name, n, p)
    print(name, N, "cases, all zeros real")
bad = real_rooted(power(product([arb(1)]*20), 1.2))
assert not bad
print("control (1+X)^20, p = 1.2: nonreal zeros found")
