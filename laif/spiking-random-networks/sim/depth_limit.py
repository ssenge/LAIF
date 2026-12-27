"""Infinite-width limit, static input, L=2: exact covariance of layer-1 patterns, MC for the output pair."""
import re, numpy as np
from scipy.stats import norm
T, th = 3, .5
def pattern(I):                       # (T,len) spikes for scalar drive I (static input)
    I = np.atleast_1d(I); u = 0*I; s = -np.ones_like(I); o = []
    for t in range(T): u = u+I-th/2*(s+1); s = np.where(u > th, 1., -1.); o.append(s)
    return np.array(o)
bp = np.array(sorted({th*m/k for k in range(1, T+1) for m in range(1, k+1)}))
def cov1(nu):                         # E of (s,D)(s,D)^T, D=s'-s; exact in I, quadrature in Z
    r = 1-2*nu; q = np.sqrt(1-r*r); z = np.linspace(-9, 9, 3001); wz = norm.pdf(z)*(z[1]-z[0]); C = 0
    for zi, w in zip(z, wz):
        e = np.sort(np.r_[bp, (bp-q*zi)/r]); mid = np.r_[e[0]-1, (e[1:]+e[:-1])/2, e[-1]+1]
        m = np.diff(np.r_[0, norm.cdf(e), 1]); s = pattern(mid); v = np.vstack([s, pattern(r*mid+q*zi)-s])
        C = C+w*(v*m)@v.T
    return C
def cls(nu, L, R, rng):
    if L == 1: C = np.block([[np.ones((T, T)), -2*nu*np.ones((T, T))], [-2*nu*np.ones((T, T)), 4*nu*np.ones((T, T))]])
    else: C = cov1(nu)
    d = np.sqrt(np.diag(C)); val, vec = np.linalg.eigh(C/np.outer(d, d)); S = d[:, None]*vec*np.sqrt(np.clip(val, 0, None))
    N = []
    for _ in range(2):
        g = S@rng.normal(size=(2*T, R)); n2 = []
        for inp in (g[:T], g[:T]+g[T:]):
            u = np.zeros(R); s = -np.ones(R); c = np.zeros(R)
            for t in range(T): u = u+inp[t]-th/2*(s+1); s = np.where(u > th, 1., -1.); c += s
            n2.append(c)
        N.append(n2)
    return ((N[1][0] > N[0][0]) != (N[1][1] > N[0][1])).mean()
if __name__ == "__main__":
    rng = np.random.default_rng(11)
    for L in (1, 2):
        nus = np.array([1e-2, 1e-4, 1e-6, 1e-8, 1e-10])[:3 if L == 1 else 5]
        P = np.array([np.mean([cls(v, L, 400000, rng) for _ in range(5)]) for v in nus])
        print(f"limit n=inf T=3 L={L} nu={nus} P={P.round(5)} slopes {(-np.diff(np.log(P))/np.log(100)).round(3)} P/nu^a={(P/nus**.5**L).round(3)}", flush=True)
        assert (abs(-np.diff(np.log(P))/np.log(100)-.5**L) < .03).all()
    print("all asserts passed")
