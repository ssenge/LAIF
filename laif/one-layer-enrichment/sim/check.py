"""Checks of the constants and inequalities in PROOFS.md. One core, seconds."""
import numpy as np
from math import log, sqrt, pi, exp, e, ceil
from scipy.stats import beta, norm
from scipy.special import gammaln
from scipy.integrate import quad

def cap(b, d):                       # P(<w,X> > b), X uniform on S^{d-1}
    q = .5*beta.sf(b*b, .5, (d-1)/2)
    return q if b >= 0 else 1-q
def both(h, d, delta):               # P(X, X' both in {t > h}), <X,X'> = 1-delta^2/2, h > 0
    c, s = sqrt(1-delta**2/4), delta/2
    lC = gammaln(d/2)-gammaln((d-1)/2)-.5*log(pi)
    def g(u):
        y = (c*u-h)/(s*sqrt(1-u*u))
        return exp(lC+(d-3)/2*np.log1p(-u*u))*(1. if y >= 1 else beta.cdf(y*y, .5, (d-2)/2))
    lo = h/c; w = 1/(sqrt(d)*max(1, lo*sqrt(d)))
    return sum(quad(g, lo+i*w, min(lo+(i+1)*w, .999), epsabs=0, epsrel=1e-7)[0] for i in range(25) if lo+i*w < .999)

# Lemma 1: cap bound and C_d bound
for d in (6, 50, 3600, 10**5):
    for b in np.linspace(0, .9, 40):
        assert cap(b, d) <= .5*(1-b*b)**((d-1)/2)*(1+1e-9)
    for k in (d, d-1):
        assert exp(gammaln(k/2)-gammaln((k-1)/2))/sqrt(pi) >= sqrt(d/(4*pi))
# Lemma 2: P(both > b^+ + tau0) >= e^-13 p^kappa / ln m whenever p >= 1/(16m)
worst = 1e9
for m in (404, 10**4, 10**8, 10**14):
    l = log(m)
    for d in (ceil(100*l*l), ceil(1000*l*l)):
        t0 = 1/sqrt(d*l)
        for delta in (.01, .1, .5, 1., 1.2, 1.4):
            kap = 4/(4-delta**2)
            for x in (-5, 0, 1, 2, 3, 4, 5, 6, 7, 8):
                b = x/sqrt(d); p = cap(b, d)
                if p >= 1/(16*m):
                    worst = min(worst, both(max(b, 0)+t0, d, delta)*l/p**kap)
print('Lemma 2 smallest ratio', worst, 'proved', exp(-13)); assert worst >= exp(-13)
# constants of Lemma 2 at the worst corner l=6, d=100 l^2 (all terms decrease in l and d)
l, d = 6., 3600.
A = sqrt(2*(1+log(8)/l)*d/(d-1)); assert A <= 1.65
B2 = (sqrt(2)*A+4/l)**2; assert B2 <= 9.1
loss = 4*sqrt(2)*A + 8/l + B2**2/2/100 + A*A/600
assert loss <= 11.1 and -loss+log(2/(4*pi)) >= -13
# Lemma 3
assert log(1/8)-13 >= -16
for l in np.linspace(6, 200, 400):
    for d in (100*l*l, 1e4*l*l):
        assert (d+1)*(log(18)+.5*log(d*l))+2.5 <= d*log(d)
assert log(8*256)+13 <= 21
for l in np.linspace(6, 200, 400):     # hypotheses can hold: d = 100 l^2, L = L0, delta = 6/5
    d = 100*l*l; rho = 1-.72; k = 4/(4-1.44)
    assert rho**2*(d-1) >= 4*(log(2)+21+k*l+log(l)+log(d)+log(log(d)))
# Theorem A, B constants
assert log(7/32)-16 >= -18 and log(7/32/4)-16 >= -19
for D in np.linspace(.01, 1.41, 50):
    k = 4/(4-D*D); assert abs((k-1)/k-D*D/4) < 1e-12
assert 8*sqrt(2*pi)*sqrt(2) <= 29 and 32*exp(1.5)*sqrt(2*pi)*2**1.5 <= 1020
assert 2*(1-log(4)) < -.77 and .77*4 > 3
# Theorem B by simulation: clustered points, threshold and ReLU, delta = 1.3
rng = np.random.default_rng(0)
m, D, L, n = 40000, 1.3, 40, 2000; K = 2*L; k = 4/(4-D*D)
g = rng.normal(size=(L, n)); g /= np.linalg.norm(g, axis=1)[:, None]
h = rng.normal(size=(L, n)); h -= (h*g).sum(1)[:, None]*g; h /= np.linalg.norm(h, axis=1)[:, None]
c, s = sqrt(1-D*D/4), D/2
X = np.vstack([c*g+s*h, c*g-s*h]); G = X@X.T; np.fill_diagonal(G, -1)
assert G.max() <= 1-D*D/2+1e-9
lam = 4*log(2*K); b = sqrt(2/k*log(m/lam)); p = norm.sf(b)
Z = np.zeros((K, m), np.float32)
for i in range(0, m, 5000): Z[:, i:i+5000] = X@rng.normal(size=(n, 5000))
P = (Z > b).astype(np.float32); O = P@P.T; N = np.diag(O).copy(); np.fill_diagonal(O, 0)
print('threshold: max overlap', O.max(), '<= 2 lam', 2*lam, '; min norm^2', N.min(), '>= mp/2', m*p/2)
assert O.max() <= 2*lam and N.min() >= m*p/2
R = np.maximum(Z-b, 0); O = R@R.T; N = np.diag(O).copy(); np.fill_diagonal(O, 0)
p1 = norm.sf(b+1/b); assert O.max() <= 2*lam*2*log(4*m*K) and N.min() >= m*p1/2/b**2
# K <= m: one unit per point is exact
I = (X@X.T > 1-D*D/2+1e-9); assert (I == np.eye(K, dtype=bool)).all()
# final step of Theorem A as an inequality between the numbers
for _ in range(2000):
    mm = rng.integers(2, 50); be = rng.uniform(0, 1); eta = rng.uniform(1e-4, 1); r2 = rng.uniform(.01, 1)
    ph = rng.uniform(0, 1, mm); M2 = rng.uniform(0, 1, mm)*eta/r2; S = ph*M2
    assert (S*ph**be).sum() >= (r2/eta)**be*mm**(-be)*S.sum()**(1+be)*(1-1e-9)
print('all checks passed')
