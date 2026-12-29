"""Checks for proofs/CAPACITY.md: closed forms, exponents, Poisson law at lambda=inf, planted wrong recall."""
import numpy as np
from scipy.special import lambertw, betainc
from scipy.optimize import brentq
L = np.log(2)
I = lambda r: (r*r-1)/2-np.log(r)
r0 = lambda a, l: np.sqrt(a/(l*(1-l/2))) if l < 1 else np.sqrt(2*a)

# 1. (D13) of [1], minimized on a grid, against the closed form
def A(a, l):
    r = np.linspace(1e-3, 3, 200001); z = r0(a, l)
    return min(I(min(z, 1.)), (I(r)+r*r/2)[r >= z].min()-a)
lb = lambda l: brentq(lambda a: A(a, l)-a, 1e-6, .499*(l*(2-l) if l < 1 else 1), xtol=1e-9)
am = lambda l: -l*(2-l)/(2*(1-l)**2)*lambertw(-(1-l)**2/np.e).real
ac = lambda l: min(L/4, am(l)) if l < 1 else L/4
for l in [.01, .05, .2, .4, .6, .69, .71, .8, .95, 1, 1.5, 10]:
    assert abs(lb(l)-ac(l)) < 2e-6, (l, lb(l), ac(l))
xc = -lambertw(-1/(np.e*2**.5)).real
lc = 1-np.sqrt(1-L/(2*xc))
assert abs(lc-.70091) < 1e-5 and abs(am(lc)-L/4) < 1e-12
for l in [1e-4, 1e-5]:
    assert abs((am(l)-l+2*l**1.5)/l**2-17/6) < 10*l**.5
g = np.linspace(.001, .999, 5000)
assert (np.diff([am(l) for l in g]) > 0).all() and all(ac(l) < l*(1-l/2) for l in g)
print("lambda_c", lc, " alpha_c(.1,.3,.5) =", ac(.1), ac(.3), ac(.5))

# 2. inequalities used for the choice of r in the upper bound
for a in np.linspace(L/4+1e-9, 3, 3000):
    r2 = .5 if a < .25 else 2*a+1e-7
    r, s = np.sqrt(r2), np.sqrt(1+r2)
    assert r2 > 2*a and I(r)+r2/2 < 2*a and I(r) < a and I(s) < a
    assert abs(I(r)+I(s)-.5*np.log(1-r2/s**2)-(I(r)+r2/2)) < 1e-9

# 3. lambda = infinity: P(all retrieved) = exp(-m), m = P(P-1) Pr(t_N >= sqrt N)
p = lambda N: .5*betainc(N/2, .5, .5)
assert abs(p(1000)*2.**500*np.sqrt(np.pi*1000)-1) < 5e-3
rng = np.random.default_rng(1)
for N in (16, 24, 32):
    for c in (.3, 1, 2.5):
        P = round((c/p(N))**.5); m = P*(P-1)*p(N); T = 1500 if N < 32 else 500; ok = 0; tot = 0
        for _ in range(T):
            X = rng.standard_normal((P, N)).astype(np.float32); G = X@X.T
            d = np.diag(G).copy(); np.fill_diagonal(G, -np.inf)
            h = int((G >= d[:, None]).sum()); ok += h == 0; tot += h
        f = ok/T
        print(f"N={N} P={P} m={m:.3f} mean hits {tot/T:.3f}  P(all) sim {f:.3f}  exp(-m) {np.exp(-m):.3f}")
        assert abs(tot/T-m) < 6*np.sqrt(3*m/T)     # exact first moment
        assert f >= np.exp(-m)-.06                 # clustering of hits can only show as a surplus here
# 4. planted pair: gradient descent from b ends at nu (step 1/2)
N, M = 300, 4000
X = rng.standard_normal((M, N)); u = rng.standard_normal(N); u /= np.linalg.norm(u)
b = np.sqrt(N/2)*u; w = rng.standard_normal(N); w -= (w@u)*u; nu = 1.2*b+w
X = np.vstack([b, nu, X]); x = b.copy()
for _ in range(80):
    e = X@x; e -= e.max(); q = np.exp(e); x = .5*x+.5*(q@X)/q.sum()
assert np.linalg.norm(x-nu) < 1e-6*np.sqrt(N)
print("planted: |x-b|^2/N =", ((x-b)**2).sum()/N)
print("all ok")
