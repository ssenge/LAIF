"""Checks for PROOF.md. None of the proofs depends on this program (numpy, scipy; a few seconds).
A  law of the (degree, leaf degree) profile: trees grown one by one against the block process, exact fractions
B  mean leaf fraction of the finite tree, exact chain
C  n_k from the recursion of Theorem 1 against the tail formulas of Theorems 2 to 6
D  one simulated tree
E  the exact integral (E) for a = 1, 2, 3 against the recursion and against Theorems 3 and 4 up to k = 10^12
F  the leaf-degree integral against the rate equation of [1] and against its tail formulas"""
import numpy as np, random
from fractions import Fraction as Fr
from collections import defaultdict, Counter
from math import gamma, sqrt, pi, exp, log, lgamma
from scipy.optimize import brentq
from scipy.integrate import quad

th = lambda a: .5+sqrt(a*a+.25)

def trees(N, a):                       # exact law of the (k,l) profile, growing actual labelled trees
    cur = {(): Fr(1)}
    prof = []
    for n in range(1, N+1):            # tree on n vertices, tuple of parents of 1..n-1
        P = defaultdict(Fr); nxt = defaultdict(Fr)
        for t, w in cur.items():
            adj = [[] for _ in range(n)]
            for i, p in enumerate(t, 1): adj[i].append(p); adj[p].append(i)
            k = [len(x) for x in adj]; l = [sum(k[u] == 1 for u in x) for x in adj]
            P[tuple(sorted(zip(k, l)))] += w
            K = sum(l)+a*n
            for v in range(n): nxt[t+(v,)] += w*(l[v]+a)/K
        prof.append(P); cur = nxt
    return prof

def blocks(N, a):                      # exact law via blocks: nonleaf vertex + its leaves; start = 3-path
    cur = {((2, 2),): Fr(1)}; out = [cur]
    for n in range(3, N):
        nxt = defaultdict(Fr)
        for s, w in cur.items():
            K = sum(l for _, l in s)+a*n
            for i, (k, l) in enumerate(s):
                r = s[:i]+s[i+1:]
                nxt[tuple(sorted(r+((k+1, l+1),)))] += w*(l+a)/K
                if l: nxt[tuple(sorted(r+((k, l-1), (2, 1))))] += w*a*l/K
        cur = dict(nxt); out.append(cur)
    return out

def full(s): return tuple(sorted(s+((1, 0),)*sum(l for _, l in s)))

def law(a, kmax, r=1.):                # q[k]=r^k n_k, q computed by wavefront w=l+2d, k=d+l+1; also m_l small l
    t = th(a); n = np.zeros(kmax+1); small = {}
    prev = None; D = np.arange(kmax+1)
    for w in range(0, 2*kmax):
        l = w-2*D; ok = (l >= 0) & (D+l+1 <= kmax)
        cur = np.zeros(kmax+1)
        if w == 0: cur[0] = r*t/(t+a)
        else:
            L = l.astype(float)
            x = np.where(l >= 1, (L-1+a)*r*prev, 0.)
            x[1:] += a*(L[1:]+1)*prev[:-1]
            cur = np.where(ok, x/(t+L+a+a*L), 0.)
        i = np.nonzero(ok)[0]; np.add.at(n, i+l[i]+1, cur[i])
        for d in i[:0 if w > 12 else None]: small[(int(d+l[d]+1), int(l[d]))] = cur[d]/r**(d+l[d]+1)
        prev = cur
    return n, small

def const(a):
    """returns r and function k -> predicted r^k n_k"""
    t = th(a); yc = (1+a)**2/(4*a); k0 = (1+a)*(a-1)/(4*a); tp = t-a*(a-1)/2
    if a < 1:
        s = t/(1-a); C = s*(1-a)**(-2*s)*exp(lgamma(a+s)-lgamma(a)); return 1., lambda k: C*k**(-s-1)
    if a == 1: return 1., lambda k: 2*t*exp(t)*sqrt(pi/3)*k**-.5*np.exp(-3*(pi*t/4)**(2/3)*k**(1/3))
    if abs(tp) < 1e-9: C = t*yc*gamma(a/2)/(2*sqrt(pi))*k0**-a*((1+a)/2)**(a-1); return yc, lambda k: C*k**(-(a+1)/2)
    if tp > 0:
        q = 8*pi**2/((1+a)**2*tp)
        C = t*yc*(tp/k0)**a*exp(tp/k0)/gamma(a)*sqrt(2*pi/(3*tp))*q**(1/6)
        return yc, lambda k: C*k**(-5/6)*np.exp(-1.5*tp*(q*k)**(1/3))
    X = 1+t/a; yp = X*(1+a-X)/a; Dd = 1+a-2*X; A = (1+a-X)*(a-X)/(a*Dd)
    return yp, lambda k: t*Dd*A**-a/a**2

def m(a, l, OFF=0):
    t = th(a)
    def f(s):                          # s = age
        e = np.exp(-abs(1-a)*s)
        q, p = (s/(1+s), 1/(1+s)) if a == 1 else ((1-e)/(1-a*e), (1-a)*e/(1-a*e)) if a < 1 else ((1-e)/(a-e), (a-1)/(a-e))
        return 0. if q <= 0 else t*exp(-t*s+lgamma(l+a)-lgamma(a)-lgamma(l+1)+a*log(p)+l*log(q)+(l*log(a) if a > 1 else 0)+OFF)
    return quad(f, 1e-14, 60 if a != 1 else 200, limit=500, epsabs=0, epsrel=1e-11, points=(.1, 1, 5, 20))[0]

def integral(a, k):
    """n_k y_c^k / (tail formula) from the exact integral (E), a = 1, 2, 3"""
    t = th(a); yc = (1+a)**2/(4*a); k0 = (1+a)*(a-1)/(4*a); tp = t-a*(a-1)/2
    if a == 1: lp = log(2*t*sqrt(pi/3))+t-.5*log(k)-3*(pi*t/4)**(2/3)*k**(1/3)
    else:
        q = 8*pi**2/((1+a)**2*tp)
        lp = log(t*yc/gamma(a)*sqrt(2*pi/(3*tp))*q**(1/6))+a*log(tp/k0)+tp/k0-5/6*log(k)-1.5*tp*(q*k)**(1/3)
    w = (tp*pi*a*yc/(2*k))**(1/3)*np.exp(np.linspace(-4, 4, 20001)); ka = k0-w*w/a; Rw = np.hypot(w, ka)
    e = np.exp(-pi*tp/w)
    r = {1: 1/(Rw*(1+e)), 2: tp/(Rw**2*(1-e)), 3: (tp*tp+w*w)/(2*Rw**3*(1+e))}[a]
    ex = -k*np.log1p(w*w/(a*yc))-tp*(pi-np.arctan2(w, ka))/w-lp
    return np.sum(t*r*2*w/a*w*np.exp(ex))*(8/20000)

if __name__ == "__main__":
    for a in (Fr(1, 2), Fr(1), Fr(3)):
        T = trees(7, a); B = blocks(11, a)
        for n in range(3, 8):
            S = defaultdict(Fr)
            for s, w in B[n-3].items(): S[full(s)] += w
            assert dict(S) == dict(T[n-1]), (a, n)
        _, sm = law(float(a), 12)
        for n in (5, 8, 11):
            e = defaultdict(float)
            for s, w in B[n-3].items():
                for x in full(s): e[x] += float(w)/n
            print("A a=%s N=%d" % (a, n), {x: (round(e[x], 4), round(sm[x], 4)) for x in ((1, 0), (2, 0), (2, 1), (3, 2))})
    for a in (.5, 1., 3.):             # E N1 / N exact chain
        N = 3; p = np.zeros(2003); p[2] = 1; j = np.arange(2003)
        while N < 2000:
            d = a*j/(j+a*N); p = p*d+np.r_[0, (p*(1-d))[:-1]]; N += 1
        print("B a=%g E N1/N at 2000: %.6f limit %.6f" % (a, p@j/N, th(a)-a))
    ac = brentq(lambda a: a**3-2*a*a-5*a+2, 2, 4, xtol=1e-15); print("a_c", ac)
    for a in (.3, 1-3**-.5, 1., 2., 3., ac, 5., 8.):
        r, f = const(a); q, _ = law(a, 3200, r)
        ks = np.array([50, 400, 800, 1600, 3200]); R = q[ks]/f(ks)
        print("C a=%.5f ratio exact/predicted at k=50,400,800,1600,3200:" % a, np.round(R, 5))
    # D: a=1, one tree; pick uniformly from (leaf-edge tokens) + (vertices)
    random.seed(5); N = 200000; k = [2, 1, 1]; l = [2, 0, 0]; leaves = [1, 2]; par = [0, 0, 0]; pos = {1: 0, 2: 1}
    for n in range(3, N):
        u = random.randrange(n+len(leaves)); v = u if u < n else par[leaves[u-n]]
        if k[v] == 1:                  # v stops being a leaf
            l[par[v]] -= 1; i = pos.pop(v); z = leaves.pop()
            if z != v: leaves[i] = z; pos[z] = i
        k[v] += 1; l[v] += 1; k.append(1); l.append(0); par.append(v); pos[n] = len(leaves); leaves.append(n)
    c = Counter(zip(k, l)); _, sm = law(1., 12)
    print("D", {x: (c[x]/N, round(sm[x], 5)) for x in ((1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (4, 3))})
    for a in (1, 2, 3):
        r, f = const(float(a)); q, _ = law(float(a), 3200, r)
        print("E a=%d integral/recursion at k=5,100,3200:" % a, ["%.12f" % (integral(a, k)*f(k)/q[k]) for k in (5, 100, 3200)],
              "integral/formula - 1 at k=3200,1e4,1e9,1e12:", ["%.2e" % (integral(a, k)-1) for k in (3200, 1e4, 1e9, 1e12)])
    for a in (.3, 1., 2., 5.):
        t = th(a); c = lambda l: (l*(1+a)+a+t)*M[l]-((l-1+a)*M[l-1] if l else 0)*(a if a > 1 else 1)-a*(l+1)*M[l+1]/(a if a > 1 else 1)-(t if l == 0 else 0)
        M = [m(a, l) for l in range(6)]
        l = 1000; OFF = 2*(t*l)**.5 if a == 1 else 0
        if a < 1: s = t/(1-a); p = s*(1-a)**-s*gamma(a+s)/gamma(a)*l**(-s-1)
        elif a == 1: p = t**.75*pi**.5*exp(t/2)*l**-.25
        else: s = t/(a-1); p = gamma(1+s)/gamma(a)*(1-1/a)**(a-s)*l**(a-1-s)
        print("F a=%g residuals of (73):" % a, ["%.1e" % c(i) for i in range(5)], "m_1000 / tail constant: %.4f" % (m(a, l, OFF)/p))
    print("C(a=1) for m_l =", th(1)**.75*pi**.5*exp(th(1)/2))
