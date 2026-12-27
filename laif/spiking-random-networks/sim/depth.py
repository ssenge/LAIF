"""Checks for proofs/DEPTH.md. Exact quadrature / exact Markov chain where possible, Monte Carlo elsewhere."""
import numpy as np
from scipy.integrate import quad
from scipy.stats import norm, binom
rng = np.random.default_rng(1)

def sep(c, a, b):
    """P[c separates X=<g,a>, Y=<g,b>], a,b in R^2, exact by conditioning on X."""
    sx = np.hypot(*a); beta = np.dot(a, b)/sx**2; r = np.sqrt(max(b@b-beta**2*sx**2, 0))
    f = lambda x, s: norm.pdf(x/sx)/sx*norm.cdf(s*(c-beta*x)/r)
    hi = 12*sx
    p2 = [v for v in (c-3*r, c-r, c, c+r, c+3*r) if -hi < v < hi]
    up = quad(lambda x: f(x, -1), -hi, min(c, hi), limit=400, points=[v for v in p2 if v < min(c, hi)] or None)[0]
    dn = quad(lambda x: f(x, 1), c, hi, limit=400, points=[v for v in p2 if v > c] or None)[0] if c < hi else 0
    return up+dn

# A. Lemma 1: sep <= (tau/2) min(1/c, 1/sigma_min);  sum over levels <= 1.3 tau/theta
w1 = w2 = w3 = 0
for _ in range(1500):
    a = rng.normal(size=2)*10**rng.uniform(-2, 1); d = rng.normal(size=2)*10**rng.uniform(-3, 1)
    b = a+d; tau = np.hypot(*d); c = 10**rng.uniform(-2, 1)
    s = np.linspace(0, 1, 2001)[:, None]; smin = np.sqrt((((1-s)*a+s*b)**2).sum(1).min())
    p = sep(c, a, b); w1 = max(w1, p*c/tau); w2 = max(w2, p*smin/tau)
for _ in range(60):
    a = rng.normal(size=2); d = rng.normal(size=2)*10**rng.uniform(-3, 0); th = 10**rng.uniform(-.7, .7)
    M = int(9*max(np.hypot(*a), np.hypot(*(a+d)))/th)+2
    w3 = max(w3, sum(sep(th*m, a, a+d) for m in range(1, M))*th/np.hypot(*d))
print(f"A  max p*c/tau={w1:.3f} (<=.5)  max p*sigma_min/tau={w2:.3f} (<=.5)  max sum*theta/tau={w3:.3f} (<=1.3)")
assert w1 <= .5 and w2 <= .5 and w3 <= 1.3

# B. T=1 formula and its two bounds
def p1(delta, th):
    return quad(lambda f: np.exp(-th**2/(1+np.cos(f))), 0, 2*np.arcsin(np.sqrt(delta)))[0]/np.pi
for th in (0, .01, .5, 1, 2):
    for de in (1e-6, 1e-3, .1, .5, .9, .999):
        p = p1(de, th); al = 2*np.arcsin(np.sqrt(de))
        if de < 1: assert abs(p-sep(th, np.array([1., 0]), np.array([np.cos(al), np.sin(al)]))) < 1e-6
        assert np.sqrt(2)/np.pi*np.exp(-th**2)*np.sqrt(de) <= p+1e-12 and p <= np.exp(-th**2/2)*np.sqrt(de)+1e-12
print("B  T=1 closed form = quadrature; kappa sqrt(d) <= p <= exp(-th^2/2) sqrt(d)")

# C. T=1 network of depth L: exact Markov chain of the number of differing neurons, any width
def chain(n, L, th, h):
    ps = np.array([p1(k/n, th) for k in range(n+1)]); mu = np.zeros(n+1); mu[h] = 1; e = []
    for l in range(L):
        e.append(mu@ps)
        if l < L-1: mu = binom.pmf(np.arange(n+1)[:, None], n, ps[None, :])@mu
    return np.array(e)
for n in (1, 2, 5, 40, 1200):
    for th in (.01, .5, 1.):
        for h in sorted({1, max(1, n//20), n}):
            e = chain(n, 4, th, h); nu = h/n; l = np.arange(1, 5)
            assert (e <= np.exp(-th**2*(1-.5**l))*nu**(.5**l)*(1+1e-9)).all()
            if n == 1200: assert (e >= np.exp(-2*th**2)/(2*np.pi**2)*nu**(.5**l)).all()
n = 1200; E = np.array([chain(n, 4, .5, h) for h in (1, 32)])
sl = np.log(E[1]/E[0])/np.log(32)
print("C  exact chain n=1200, theta=.5: slopes in nu for L=1..4:", sl.round(3), "expected .5 .25 .125 .0625")
assert (abs(sl-.5**np.arange(1, 5)) < .03).all()
for L_, d in ((1, .2), (2, .1)):   # classifier identity d(1-d/2), two output neurons, tie -> class 1
    q = rng.choice(4, size=(400000, 2), p=[.5-d/2, .5-d/2, d/2, d/2])   # 0:(-,-) 1:(+,+) 2:(-,+) 3:(+,-)
    X = np.isin(q, (1, 3)); Y = np.isin(q, (1, 2)); f = lambda S: ~S[:, 0] & S[:, 1]
    assert abs((f(X) != f(Y)).mean()-d*(1-d/2)) < .004

# D. networks with T>1
def layer(inp, W, th):
    """inp: list of (T,n) spike arrays, same weights W (m,n)"""
    out = []
    for a in inp:
        u = np.zeros(W.shape[0]); s = -np.ones(W.shape[0]); o = []
        for t in range(a.shape[0]):
            u = u+W@a[t]-th/2*(s+1); s = np.where(u > th, 1., -1.); o.append(s)
        out.append(np.array(o))
    return out
def net(n0, widths, T, th, h, reps, dyn=False, nL=2):
    dif = cl = 0
    for _ in range(reps):
        x = rng.choice([-1., 1.], size=(T if dyn else 1, n0)); y = x.copy()
        for t in range(len(x)): y[t, rng.choice(n0, h, replace=False)] *= -1
        z = [np.broadcast_to(v, (T, n0)) for v in (x, y)]; n = n0
        for m in list(widths)+[nL]:
            z = layer(z, rng.normal(size=(m, n))/np.sqrt(n), th); n = m
        dif += (z[0] != z[1]).any(0).mean(); N = [v.sum(0) for v in z]; cl += N[0].argmax() != N[1].argmax()
    return dif/reps, cl/reps
tight = 0
for T, th, n0, w, h, dyn in ((3, 1., 50, (1, 1), 1, 0), (3, 2., 100, (1, 30), 1, 1), (4, 3., 400, (7,), 1, 1), (2, 5., 100, (3, 50, 2), 1, 1), (2, 4., 200, (20,), 2, 1)):
    d, c = net(n0, w, T, th, h, 1500, dyn); L = len(w)+1; K = 1.3*T*(T+1)/th; e = .5**L
    B = K**(2-2*e)*(h/n0)**e; tight = max(tight, d/B); assert d <= B+.02 and c <= 2*B+.03
print(f"D1 Theorem 1, narrow hidden layers, static and dynamic: max ratio measured/bound = {tight:.3f}")
for th in (1e-4, 1e-2, .1, .5):          # small theta, static: no blow-up
    d, c = net(100, (100,), 3, th, 1, 1500); print(f"D2 static T=3 L=2 n=100 nu=.01 theta={th}: neuron {d:.3f} classifier {c:.3f} nu^(1/4)={.01**.25:.3f}")
    assert d <= 12*.01**.25 and d < .6
for T, L in ((3, 1), (3, 2), (3, 3)):       # classifier exponent
    r = [net(400, (400,)*(L-1), T, .5, h, R)[1] for h, R in ((1, 2500), (16, 1200))]
    print(f"D3 classifier T={T} L={L} n=400 theta=.5: P={r}, slope {np.log(r[1]/r[0])/np.log(16):.3f}, expected {.5**L}, P/nu^(2^-L)={[round(p/(h/400)**.5**L,2) for p,h in zip(r,(1,16))]}")
    # at these nu the slopes are not yet asymptotic for T>1; the exponent is tested in depth_limit.py and depth_wide.py
    assert all(.1 < p/(h/400)**.5**L < 1 for p, h in zip(r, (1, 16)))
# E. dynamic example x_2=-x_1, T=2, theta=sqrt(nu): constant probability
n0 = 10000; h = 100; th = (h/n0)**.5; R = 200000
g1, g2 = rng.normal(size=(2, R)); wF = np.sqrt(h/n0)*g1; wx = wF+np.sqrt(1-h/n0)*g2
p = (2*wF > th*(1+(wx > th))).mean(); print(f"E  dynamic example nu=.01 theta=.1: P[s_2 differs]={p:.3f} >= {norm.sf(1):.3f}"); assert p >= norm.sf(1)
print("all asserts passed")
