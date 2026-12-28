"""Numerical checks. Usage: check.py inequalities | switch | additive | family | small"""
import sys
from math import ceil, log, log2, sqrt
import numpy as np
rng = np.random.default_rng(1)

def one_step(p, lam, r, al, be, d):              # exact E[p/p+] and E[ln(p+/p)] of one coordinate for mu = 0
    D = 1+d*be; pr = [lam*p, r-lam*p, 1-r]; up = [(p+be+al)/(D+al), (p+be)/(D+al), (p+be)/D]
    return sum(q*p/u for q, u in zip(pr, up)), sum(q*np.log(u/p) for q, u in zip(pr, up))

def states(P, mu, al, be, rates):                # all outcomes of one step for a batch of states: probabilities, new states
    n, d = P.shape; pr = rates*P; out = [((P+be)/(1+d*be), 1-pr.sum(1))]
    for j in range(d):
        Q = P+be; Q[:, j] += al*P[:, j]**mu; out.append((Q/Q.sum(1, keepdims=True), pr[:, j]))
    return out

def inequalities():
    a = np.linspace(1e-3, .5, 2000); ratio = (1-np.log(1+2*a)/(2*a))/((1+a)*np.arctanh(a)/a-1); q = 1/(1+.473/2)
    assert ratio.min() > .473 and 1-q > .191 and .1/.191 < .53 and .5*(.75*.47*.809/1-.25) > 1/80
    n = 2_000_000; p = 10**rng.uniform(-9, 0, n); lam = rng.random(n)**.3; al = 10**rng.uniform(-4, -.35, n)
    d = rng.integers(2, 50, n); r = lam*p+(1-p)*rng.random(n)*(rng.random(n) < .8)
    b3 = al**2/(2*(1-al)); b4 = al**2/(1-2*al)
    s3 = (one_step(p, lam, r, al, b3, d)[1]-(al*(lam-r)-d*b3)).min(); s4 = (1+d*b4+al*(r-lam)-one_step(p, lam, r, al, b4, d)[0]).min()
    assert s3 > -1e-12 and s4 > -1e-9; print(f'Theorem 1 ratio {ratio.min():.4f}; smallest slack: Theorem 3 {s3:.1e}, Theorem 4 {s4:.1e}')
    for d in (2, 3, 5, 12):
        for mu in (.5, 1, 2):                    # Lemma A, no spike of the others left out
            m = min(mu, 1); th = 1+m/2; v = (.75/(d-1))**mu; y1 = (v/23)**(2/m); kap = 3*v/32
            x = y1/2*rng.random(2000)**3+1e-300; O = rng.dirichlet(np.full(d-1, .3), 2000); P = np.c_[x, (1-x)[:, None]*O]
            for al in (1., .1, .01):
                for f in (0., 1e-3, .5):
                    be = al*y1*f; G = 2*be*(be/al/kap)**(m/2); R = np.full(d, .5); R[0] = 1
                    E = sum(pr*S[:, 0]**th for S, pr in states(P, mu, al, be, R)); assert (E-x**th <= G+1e-12*x**th+1e-300).all()
        for mu in (-.5, -1, -2):                 # Lemma C
            M = -mu; z = min(1/(8*d), (11*d)**(-1/M), 4**(1-M)/(11*d)); eta = z/4; k = eta**(M+1)
            x = eta+(z-eta)*rng.random(2000); O = rng.dirichlet(np.ones(d-1), 2000)*.999+.001/(d-1); P = np.c_[x, (1-x)[:, None]*O]
            P = P[(P >= eta).all(1)]; y = (1-P[:, 0])/P[:, 0]; assert len(P) > 50
            for al in (k, k/5):
                for be in (0., al*1e-3, al*.1, al*10):
                    R = rng.uniform(.5, 1, P.shape); E = sum(pr*((1-S[:, 0])/S[:, 0]/y)**(k/al) for S, pr in states(P, mu, al, be, R)); assert (E <= 1+1e-12).all()
    print('Lemmas A and C: no violation')

def simulate(lams, al, mu=1., be=0., noise=False, runs=200):   # regret of each run, time clock
    T, d = lams.shape; w = np.full((runs, d), 1/d); G = np.zeros(runs)
    for L in lams:
        r = w*L; G += r.sum(1); j = (rng.random(runs)[:, None] > r.cumsum(1)).sum(1); s = np.where(j < d)[0]
        inc = np.zeros((runs, d)); inc[s, j[s]] = al*w[s, j[s]]**mu
        if noise: inc[s] += al*w[s]*rng.uniform(-1, 1, (len(s), d))
        w = w+inc+be; w /= w.sum(1, keepdims=True)
    return lams.sum(0).max()-G
def two(T, s, A, B): return np.array([A]*s+[B]*(T-s), float)

def switch():
    T = 8000
    for al in (1/T, 10/T, T**-.5, .1, .5):
        v = [simulate(two(T, s, (1, .5), (.5, 1)), al, noise=True).mean()/T for s in (T, T//4)]
        assert max(v) > 1/80; print(f'T={T} alpha={al:.4f}: regret/T {v[0]:.3f} (no change), {v[1]:.3f} (change at T/4)')
    for al, s in ((.2, 20), (.1, 40)):
        ex = s+(1+al)*((1+al)**s-1)/al; sm = rng.geometric(1/(1+(1+al)**np.arange(s, 0, -1.)), (20000, s)).sum(1).mean()
        assert abs(sm/ex-1) < .05; print(f'delay alpha={al} s={s}: formula {ex:.1f}, simulated {sm:.1f}')

def additive():
    for d in (2, 5):
        for T in (2000, 8000, 32000):
            al = sqrt(2*log(d)/(d*T)); be = al*al/(2*(1-al)); bound = log(d)/al+d*al*T/(2*(1-al)); e = np.eye(d); h = np.full(d, .5); g = h.copy(); g[1] += sqrt(d/T)
            for name, E in (('old input silent', two(T, T//4, e[0], e[1])), ('rates 1/2 and 1', two(T, T//4, h+e[0]/2, h+e[1]/2)), ('small gap, fixed', two(T, 0, h, g))):
                x, y = (simulate(E, al, 0, b, runs=100).mean() for b in (be, 0.)); assert x <= bound
                print(f'd={d} T={T} {name}: with relaxation {x:.0f}, without {y:.0f}, bound {bound:.0f}', flush=True)

def family(T=1024):                              # expected regret by backward recursion on a grid of ln(p_1/p_2)
    u = np.linspace(-45, 45, 1201); p = 1/(1+np.exp(-u)); q = 1/(1+np.exp(u))
    def regret(tr, seq):
        V = np.zeros_like(u)
        for l1, l2 in reversed(seq):
            A = [V[j]*(1-w)+V[j+1]*w for j, w in tr]; a, b = l1*p, l2*q; V = l1-a-b+a*A[0]+b*A[1]+(1-a-b)*A[2]
        return V[600]
    seqs = [[(1, .5)]*T]+[[(0, 1)]*s+[(1, .5)]*(T-s) for s in (T//32, T//8)]
    for W in (T//4, T//16, T//64):
        for r in (W//16, W//5): seqs += [(([(0, 1)]*r+[(1, .5)]*(W-r))*(T//W+1))[:T], (([(1, .5)]*(W-r)+[(0, 0)]*r)*(T//W+1))[:T]]
    low = 1.
    for mu in (.5, 1, 2, -.5, -1, -3):
        for al in (1, .3, .1, .03):
            row = []
            for b in (0, 1e-4, 1e-3, 1e-2, .1, 1):
                tr = []
                for A, C in ((p+al*p**mu, q), (p, q+al*q**mu), (p, q)):
                    x = np.clip((np.log(A+al*b)-np.log(C+al*b)-u[0])/(u[1]-u[0]), 0, 1199.999999); tr.append((x.astype(int), x-x.astype(int)))
                row.append(max(regret(tr, s) for s in seqs)/T)
            low = min(low, *row); print(f'mu={mu} alpha={al}: '+' '.join(f'{x:.3f}' for x in row), flush=True)
    print(f'smallest worst-case regret/T over all parameters: {low:.3f}'); assert low > .05
def small():
    x = simulate(two(16000, 0, (1, .5), (1, .5)), .02, .2, .0002, runs=100)/16000
    print(f'mu=0.2, rates (1, 1/2), T=16000: regret/T {x.mean():.4f} (standard error {x.std()/10:.4f})'); assert .006 < x.mean() < .011
if __name__ == '__main__': {'small': small, 'inequalities': inequalities, 'switch': switch, 'additive': additive, 'family': family}[sys.argv[1]]()
