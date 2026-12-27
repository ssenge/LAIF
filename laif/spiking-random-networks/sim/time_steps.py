"""Checks for proofs/TIME.md. Fails (assert) if a lemma or an explicit constant is wrong."""
import numpy as np
from math import erf, exp, log, pi, sqrt, gcd, e
rng = np.random.default_rng(1)
Phi = lambda x: .5*(1+erf(x/sqrt(2)))

def train(S, th, u0=0.):
    """Definition 1 literally (beta=1); S = partial sums, last axis = time. Returns spikes (bool)."""
    X = np.diff(S, axis=-1, prepend=0.)
    u = np.full(S.shape[:-1], float(u0)) if np.isscalar(u0) else u0.copy()
    s = -np.ones(S.shape[:-1]); out = np.empty(S.shape, bool)
    for t in range(S.shape[-1]):
        u = u + X[..., t] - th/2*(s+1); s = np.where(u-th >= 0, 1., -1.); out[..., t] = s > 0
    return out
def count(S, th):
    """Recursion (1): N increments iff S_t >= th (N+1). Returns N_t for all t."""
    N = np.zeros(S.shape[:-1], int); out = np.empty(S.shape, int)
    for t in range(S.shape[-1]):
        N = N + (S[..., t] >= th*(N+1)); out[..., t] = N
    return out
def paths(m, T):
    """mixed families of paths: walks, coherent drifts, big hops, oscillation"""
    a = rng.normal(size=(m, T)).cumsum(1); b = rng.normal(size=(m, 1))*np.arange(1, T+1)
    c = rng.normal(size=(m, T))*rng.uniform(.3, 6, size=(m, 1)); d = b*.7 + c
    return np.concatenate([a, b, c, d, a+c])

# 1. recursion, shift lemma, scaling lemma
S = paths(20000, 25)
for th in (.21, 1., 2.7):
    N = count(S, th)
    assert (train(S, th).cumsum(-1) == N).mean() > .99999
    a = rng.uniform(0, 3, size=(len(S), 1)); Na = count(S+a, th)
    assert (Na >= N).all() and (count(S+th, th) <= N+1).all()
    lam = 1+rng.exponential(1, size=(len(S), 1)); Nl = count(lam*S, th)
    assert (Nl >= N).all() and (Nl <= lam*(N+1)+1e-9).all()
print("1 recursion, shift and scaling lemmas: ok")

# 2. flips along r: exact enumeration; harmonic sum of levels in a window (R, lam R]
def flips(S, th, R, lam):
    T = len(S); ev = sorted((th*k/S[t], t, k) for t in range(T) if S[t] > 0
                            for k in range(1, T+1) if R < th*k/S[t] <= lam*R)
    out = []
    for r, t, k in ev:
        F = r*S/th; N = 0
        for u in range(t): N += F[u] >= N+1
        if N != k-1: continue
        p, q = k, k-1
        for u in range(t+1, T): p += F[u] >= p+1; q += F[u] >= q+1
        if p != q: out.append(k)
    return out
worst = 0
for S1 in paths(12, 30):
    S1 = S1 + 1e-5*rng.normal(size=30)   # generic: no two times cross at the same r, as in the proof
    for lam in (1.1, 1.5, e):
        for R in (.5, 1.3):
            ks = flips(S1, 1., R, lam); T = 30
            assert len(ks) == count(lam*R*S1, 1.)[-1]-count(R*S1, 1.)[-1]
            h = sum(1/k for k in ks); b = 1+(lam-1)*(1+log(T)); worst = max(worst, h/b); assert h <= b
print("2 critical flips = jumps of N_T; harmonic bound ok, max ratio %.2f" % worst)

# 3. static: closed form, toggle sets, upper and lower constants
def s_static(X, T, th):
    N = lambda t: np.clip(np.floor(t*X/th), 0, t)
    return N(T), N(T)-N(T-1)
X = rng.normal(size=200000)
for T in (2, 5, 12):
    for th in (.4, 1., 3.):
        tr = train(np.outer(X, np.arange(1, T+1)), th); N, sT = s_static(X, T, th)
        assert (tr.sum(1) == N).mean() > .99999 and (tr[:, -1] == (sT > 0)).mean() > .99999
for T in range(1, 200):
    assert sum(gcd(m, t) == 1 for t in range(1, T+1) for m in range(1, t+1)) >= .27*T*T
M = 4_000_000
for T, th in ((4, 1.), (8, 1.), (8, .5), (8, 3.)):
    nu = min(th, 1)**2/(900*T*T); U = rng.normal(size=M)*sqrt(1-nu); D = rng.normal(size=M)*sqrt(nu)
    a, b = s_static(U+D, T, th), s_static(U-D, T, th); q = T*sqrt(nu)
    pN, ps = (a[0] != b[0]).mean(), (a[1] != b[1]).mean()
    assert .09*min(1, 1/th)*q <= pN <= min(1, 1.26/th)*q and .03*min(1, 1/th)*q <= ps <= min(2, 2.52/th)*q
    line = "3 static T=%d th=%.1f: P(N)/(T sqrt nu)=%.3f P(s_T)/(T sqrt nu)=%.3f" % (T, th, pN/q, ps/q)
    if th <= 1:
        nu = th*th/(24*T**4); U = rng.normal(size=M)*sqrt(1-nu); D = rng.normal(size=M)*sqrt(nu)
        df = np.zeros(M, bool)
        for t in range(1, T+1): df |= s_static(U+D, t, th)[0] != s_static(U-D, t, th)[0]
        r = df.mean()/(T*T*sqrt(nu)); assert .048 <= r <= .5*(1+1/T); line += " P(train)/(T^2 sqrt nu)=%.3f" % r
    print(line)

# 4. two-step example and Theorem 3, in the real model with +-1 vectors
def model(x, y, th, m):
    n = x.shape[1]; w = rng.normal(size=(m, n))/sqrt(n)
    A, B = x.cumsum(0), y.cumsum(0)
    return np.where(np.any(A != 0, 1), w@A.T, 0.), np.where(np.any(B != 0, 1), w@B.T, 0.)
n = 400
for p, th in ((1, .02), (4, .05)):
    z = rng.choice([-1., 1.], n); z2 = z.copy(); z2[:p] *= -1
    Sx, Sy = model(np.array([z, -z]), np.array([z, -z2]), th, 40000)
    P = (train(Sx, th)[:, 1] != train(Sy, th)[:, 1]).mean(); lb = 1-Phi(th/sqrt(p/n))
    assert P >= lb-.01; print("4 two-step n=400 d_H=%d th=%.2f: P=%.3f >= %.3f" % (p, th, P, lb))
for T, th, p, n in ((4, .5, 1, 400), (6, .8, 2, 400), (10, 1., 1, 400)):
    q = int(np.ceil(th*th*n/4)); z = rng.choice([-1., 1.], n); zp, zm, zpm = z.copy(), z.copy(), z.copy()
    zp[:p] *= -1; zm[p:p+q] *= -1; zpm[:p+q] *= -1
    x = np.array([z if t % 2 else -z for t in range(1, T)]+[-zm]); y = np.array([z if t % 2 else -zp for t in range(1, T)]+[-zpm])
    assert ((x != y).sum(1) <= p).all()
    Sx, Sy = model(x, y, th, 60000); tau = T*sqrt(p/n); assert tau <= th
    a, b = train(Sx, th), train(Sy, th); P = (a[:, -1] != b[:, -1]).mean()
    d = min(n+1, 2*T); assert .0021*tau/th <= P <= 12*(sqrt(d)+2+log(T))*tau/th
    PT = (a != b).any(1).mean(); assert PT <= 1.4*(T+1)*tau/th
    print("4 Theorem 3 T=%d th=%.1f: P(s_T)/(T sqrt nu/th)=%.4f" % (T, th, P*th/tau))

# 5. upper bounds on random time-varying inputs, fixed / random phase / random theta
for T, th in ((8, 1.), (24, 1.), (24, .2)):
    n = 100; x = rng.choice([-1., 1.], (T, n)); y = x.copy()
    y[:, 0] = 1; x[:, 0] = -1                                    # coherent one-coordinate drift
    Sx, Sy = model(x, y, th, 60000); sg = T*sqrt(1/n); m = len(Sx)
    d = min(n+1, 2*T); P = (count(Sx, th)[:, -1] != count(Sy, th)[:, -1]).mean()
    assert P <= 12*(sqrt(d)+1+log(T))*sg/th
    u = rng.uniform(0, th, (m, 1)); Pu = (count(Sx+u, th)[:, -1] != count(Sy+u, th)[:, -1]).mean()
    assert Pu <= 3.2*sg/th
    v = th*np.exp(rng.uniform(0, 1, (m, 1))); Pv = (count(Sx/v, 1.)[:, -1] != count(Sy/v, 1.)[:, -1]).mean()
    assert Pv <= (4.4+2.8*log(T))*sg/th
    print("5 T=%d th=%.1f: P(N)*th/(T sqrt nu): fixed %.3f, random phase %.3f, random theta %.3f" % (T, th, *(np.array([P, Pu, Pv])*th/sg)))

# 6. scalar constants
h = np.linspace(0, 12, 120001); f = (h+1)*np.exp(-h*h/2)/sqrt(2*pi); assert f.sum()*1e-4+(h*f).max() <= 1.415
from math import lgamma
for d in range(1, 400):
    lam = 1+1/sqrt(d); r = np.array([[lam**(i+v) for v in np.linspace(0, 1, 60)] for i in range(int(-12/log(lam)), int(5/log(lam)))])
    g = np.exp((d+1)*np.log(r)-r*r/2-(d/2-1)*log(2)-lgamma(d/2)); assert g.max(1).sum() <= 6*d
print("6 constants 1.415 and 6d: ok")
