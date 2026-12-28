"""Numerical checks. Usage: check.py levels | weight | switch | errors
levels: K_L, K_stat and sqrt(2a log b) - 1.  weight: the test function of Theorem 1.  switch: Theorems 1 and 2 with a finite-volume solver.
errors: a constant error in the input of the first phase."""
import sys
import numpy as np
from scipy.linalg import solve_banded
from scipy.optimize import brentq, minimize_scalar
from scipy.special import erfcx
X, W = np.polynomial.legendre.leggauss(200); X = (X+1)/2; W = W/2
def nu(g, a): return 1/(np.sqrt(np.pi/(2*a))*np.dot(W, erfcx(-(X+g)/np.sqrt(2*a))))
def c(K, a): return np.dot(W, np.exp(np.maximum(X+K, 0)**2/(2*a)))
def K_L(a, b): return brentq(lambda K: c(K, a)-b, -1, np.sqrt(2*a*np.log(b))+3)
def K_stat(a, b):
    gs = np.linspace(-60, 12*np.sqrt(a)+10, 8000); gs = gs[(gs+1)**2/(2*a) < 500]
    i = np.argmin([g+b*nu(g, a) for g in gs])
    r = minimize_scalar(lambda g: g+b*nu(g, a), bounds=(gs[i-1], gs[i+1]), method='bounded', options={'xatol': 1e-10}); return r.fun, r.x

def levels():
    print('   a        b     K_L  K_stat  sqrt(2a log b)-1')
    for a in (.1, 1., 5.):
        gap = []
        for b in (1.5, 3, 1e2, 1e4, 1e8, 1e16, 1e60):
            l, s = K_L(a, b), K_stat(a, b)[0]; assert l <= s; gap.append(s-l)
            print(f'{a:4} {b:8.3g} {l:7.3f} {s:7.3f} {np.sqrt(2*a*np.log(b))-1:7.3f}')
        assert gap[-1] < gap[-2] < gap[-3]

def weight():
    for a in (.1, 1., 5.):
        for b in (1.5, 3, 100):
            K = K_L(a, b)-.05; e = 1e-3; v = np.linspace(min(-K-e, 0)-3, 1, 400001); d = v[1]-v[0]; f = np.ones_like(v)
            for i in range(len(v)-1):
                if v[i] > -K-e: f[i+1] = f[i]*(1+d*(v[i]+K)/a+(d*(v[i]+K)/a)**2/2)+d*e/a
            df = np.where(v > -K-e, ((v+K)*f+e)/a, 0)
            assert f.min() >= 1 and np.diff(f).min() >= -1e-12 and (a*df-(v+K)*f).min() >= e-1e-9
            I = np.sum(f[v > 0])*d; assert I < b; print(f'a={a} b={b} K={K:.3f}: integral of f over (0,1) = {I:.4f} < b')

def B(x): x = np.where(abs(x) < 1e-9, 1e-9, x); return x/np.expm1(np.minimum(x, 700))
class Solver:                                   # implicit finite volumes, exponentially fitted flux, mesh refined at v = 1
    def __init__(s, a, b, L=14., n=700):
        s.a, s.b = a, b; u = np.linspace(0, 1, n+1); s.f = -L+(1+L)*(1-np.exp(-7*u))/(1-np.exp(-7)); s.f[-1] = 1
        s.x = (s.f[1:]+s.f[:-1])/2; s.h = np.diff(s.f); s.i0 = np.searchsorted(s.f, 0)-1; s.d = np.append(np.diff(s.x), 1-s.x[-1])
    def linear(s, p, q, dt):
        w = (q-s.f[1:])*s.d/s.a; up = s.a/s.d*B(-w); dn = s.a/s.d*B(w); M = np.zeros((3, len(p)))
        M[1] = 1+dt*up/s.h; M[1, 1:] += dt*dn[:-1]/s.h[1:]; M[0, 1:] = -dt*dn[:-1]/s.h[:-1]; M[2, :-1] = -dt*up[:-1]/s.h[1:]
        e = np.zeros(len(p)); e[s.i0] = dt/s.h[s.i0]; y = solve_banded((1, 1), M, np.c_[p, e]); k = up[-1]
        N = k*y[-1, 0]/(1-k*y[-1, 1]); return y[:, 0]+N*y[:, 1], N
    def run(s, p, h, T, first=False):           # first: input h - b n(t), n the rate of the linear equation with input h
        t = N = top = 0.
        while t < T-1e-12:
            dt = min(2e-3, .05*s.a/max((1 if first else s.b)*N, 1e-9)**2, T-t); q = p; N1 = N
            for _ in range(60):
                q, N2 = s.linear(p, h if first else h+s.b*N1, dt); done = first or abs(N2-N1) < 1e-9*(1+N1); N1 = N2
                if done or N1 > 1e5: break
            if not done or not N1 < 300: return 'blow-up', t, p, top
            p, N = q, N1; t += dt; top = max(top, N)
        return 'global', t, p, top
def switch():
    for a, b in ((1., 1.5), (1., 3.), (1., 100.), (.1, 3.)):
        s = Solver(a, b); ks, g = K_stat(a, b); kl = K_L(a, b); K = ks+.05; y = (K-g)/b
        for name, m, sd in (('near threshold', .9, .05), ('middle', -1, .5), ('far left', -6, .5)):
            p = np.exp(-(s.x-m)**2/2/sd**2)*(1-s.x); p /= p@s.h
            q = s.run(p, -g, 12., True)[2]; r = s.run(q, -K, 40.); u = s.run(q, -(ks-.05), 60.); l = s.run(p, -(kl-.1), 60.)
            assert r[0] == 'global' and r[3] <= 1.01*y and u[0] == l[0] == 'blow-up'
            print(f'a={a} b={b:g} {name}: first phase, then K_stat+0.05: {r[0]} to t=40, max N {r[3]:.4f} <= y {y:.4f}; then K_stat-0.05: {u[0]} at {u[1]:.1f}; K_L-0.1: {l[0]} at {l[1]:.2f}', flush=True)
def errors():
    a, b = 1., 3.; s = Solver(a, b); g = K_stat(a, b)[1]
    for L, err, want in ((4, 1e-2, False), (8, 0., False), (8, 1e-3, True)):
        x = 1-s.x; q = L*x*np.exp(-L*x*x/2); q /= q@s.h; p = q.copy(); t = 0.; N = n = s.linear(q, -g, 1e-9)[1]; bad = False; off = 0.
        while t < .5 and not bad:                # q, n: linear equation; p, N: network with the input -g - b n + err
            dt = min(2e-3, .05*a/max(b*max(N, n), 1e-9)**2); q, n = s.linear(q, -g, dt); N1 = N
            for _ in range(100):
                r, N2 = s.linear(p, -g+err+b*(N1-n), dt); done = abs(N2-N1) < 1e-10*(1+N1); N1 = N2
                if done or not N1 < 1e6: break
            bad = not done or not N1 < 1e3; p, N = r, N1; t += dt; off = max(off, abs(N-n))
        assert bad == want and (err or off < 1e-4); print(f'slope {L}, error {err:g}: ' + (f'blow-up at t={t:.3f}' if bad else f'no blow-up up to t=0.5, largest |N - n| {off:.1e}'), flush=True)
if __name__ == '__main__': {'levels': levels, 'weight': weight, 'switch': switch, 'errors': errors}[sys.argv[1]]()
