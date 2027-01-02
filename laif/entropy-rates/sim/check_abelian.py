"""Checks for PROOFS.md, Parts IV and V. Fixed seeds, asserts."""
import itertools, numpy as np
from scipy.linalg import expm
from scipy.special import ive
from scipy.optimize import brentq
rng = np.random.default_rng(1)
def ent(p): p = p[p > 1e-300]; return float(-(p*np.log(p)).sum())
def skel(p):
    W = int(12*np.sqrt(2*p)+25); k = np.arange(-2*W, 2*W+2); return k, ive(np.abs(k), 2*p)
def Hmax(v):                       # max entropy of an integer variable with second moment v (discrete Gaussian)
    k = np.arange(-int(15*np.sqrt(v)+30), int(15*np.sqrt(v)+30)+1)
    def law(b): q = np.exp(-b*k**2); return q/q.sum()
    b = brentq(lambda b: (law(b)*k**2).sum()-v, 1e-7, 60); return ent(law(b))
def e(p):                          # H(N | floor(N/2))
    k, q = skel(p); return ent(q)-ent(q.reshape(-1, 2).sum(1))
# 1. one-dimensional constants
worst = 0; wa = 0
for p in np.geomspace(1e-6, 3000, 400):
    k, q = skel(p); assert abs(q.sum()-1) < 1e-9 and abs((q*k*k).sum()-2*p) < 1e-6*max(1, p)
    A = Hmax(4*p)-ent(q); d = e(p)
    assert A <= 1.5 and A <= 9*d
    if p >= .25: assert d >= .21 and A <= 1.34
    else:
        assert Hmax(4*p) <= 4*p*np.log(1/(2*p))+4.6*p+1e-12 and d >= np.exp(-2*p)*p*np.log(1+1/p)-1e-12
    worst = max(worst, A/d); wa = max(wa, A)
print("sup A =", round(wa, 3), " sup A/e =", round(worst, 3))
# 2. walks
def H(R):
    L = np.diag(R.sum(1))-R; P = np.clip(expm(-L), 0, None); return ent(P.ravel())/len(R), P
def slower(R):
    B = np.triu(rng.random(R.shape)**rng.choice([.2, 1, 4])*(rng.random(R.shape) < rng.choice([.3, .6, 1])), 1)
    return R*(B+B.T)
def cayley(mods, gens, ps):
    el = list(itertools.product(*map(range, mods))); ix = {x: i for i, x in enumerate(el)}
    R = np.zeros((len(el),)*2)
    for g, p in zip(gens, ps):
        for x in el:
            for s in (1, -1): R[ix[x], ix[tuple((a+s*b) % m for a, b, m in zip(x, g, mods))]] += p
    np.fill_diagonal(R, 0); return R
def dissoc(mods, gens):
    for c in itertools.product((-1, 0, 1), repeat=len(gens)):
        if any(c) and all(sum(a*g[j] for a, g in zip(c, gens)) % m == 0 for j, m in enumerate(mods)): return False
    return True
nd = 0; mx = 0
for trial in range(250):
    mods = [(60,), (7, 9), (2,)*6, (4, 4, 4), (3, 3, 7)][trial % 5]
    d = rng.integers(1, 6)
    gens = []
    while len(gens) < d:
        g = tuple(int(rng.integers(m)) for m in mods)
        if any(g): gens.append(g)
    ps = 10**rng.uniform(-3, 1.5, d)
    R = cayley(mods, gens, ps); h1, _ = H(R); h, _ = H(slower(R))
    assert h <= h1+sum(Hmax(4*p)-ent(skel(p)[1]) for p in ps)+1e-9
    mx = max(mx, h/h1)
    if dissoc(mods, gens):
        nd += 1; assert h1 >= sum(map(e, ps))-1e-9 and h <= 10*h1
    if min(ps) >= .25:
        r = 2*ps.sum()/min(ps); assert h <= h1*(1+4*np.log(4+r))
print("abelian ok, dissociated cases", nd, "max H/H'", round(mx, 4))
# second moment of a lifted coordinate, on Z_M x Z_M with l depending on the image in Z_12
M = 24
for trial in range(5):
    ps = 10**rng.uniform(-1, 1, 2); g = (1, 5); l = np.zeros((2, 12))
    l[0], l[1] = ps[0]*rng.random(12), ps[1]*rng.random(12)
    ix = lambda a, b: (a % M)*M+b % M
    R = np.zeros((M*M,)*2)
    for a in range(M):
        for b in range(M):
            x = (a+5*b) % 12
            for y, r in ((ix(a+1, b), l[0, x]), (ix(a, b+1), l[1, x])): R[ix(a, b), y] = R[y, ix(a, b)] = r
    _, P = H(R); c = np.arange(M*M)//M
    val = (P*(M/np.pi*np.sin(np.pi*(c[:, None]-c[None])/M))**2).sum()/(M*M)
    assert val <= 2*ps[0]+1e-9
# 3. lamplighters: q=2, base = weighted graph on 5 or 6 points
mx = 0
for trial in range(24):
    n = 5+trial % 2; W = np.zeros((n, n))
    for i in range(n): W[i, (i+1) % n] = W[(i+1) % n, i] = rng.random()
    if trial % 3 == 0: W[0, 2] = W[2, 0] = 1
    sig = W.sum(1).max(); sc = 10**rng.uniform(-1, 1.3)
    N = n*2**n; R = np.zeros((N, N))
    for f in range(2**n):
        for v in range(n):
            R[f*n+v, (f ^ (1 << v))*n+v] = sig/2*sc
            for w in range(n):
                if W[v, w]: R[f*n+v, f*n+w] = W[v, w]*sc
    Delta = int((W > 0).sum(1).max()); h1, _ = H(R); S = slower(R); h, _ = H(S)
    def rng_size(A):               # expected number of base sites visited in [0,1]
        L = np.diag(A.sum(1))-A; t = 0
        for v in range(n):
            keep = np.arange(N) % n != v
            t += 1-expm(-L[np.ix_(keep, keep)]).sum()/N
        return t
    a, b = rng_size(S), rng_size(R)
    assert a <= 4.31*b and h <= a*(np.log(2)+np.log(Delta)+2.07)+1e-9
    if sig*sc >= 1: assert h1 >= .098*np.log(2)*b
    mx = max(mx, h/h1, )
print("lamplighter ok, max H/H'", round(mx, 4))
