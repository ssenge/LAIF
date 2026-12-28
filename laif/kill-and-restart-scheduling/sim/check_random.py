"""Support for Theorem E (CLOSE.md): independent random phases. (1) exact expectation formula against Monte Carlo, (2) ratio on truncated power laws tends to c(L),
(3) min of c(L) = 4 (e^{L/2}-1)(2-e^{-L/2})/L^2 enclosed in interval arithmetic."""
import random, math
from mpmath import iv
def c(L): return 4*(math.exp(L/2)-1)*(2-math.exp(-L/2))/L**2
def h(v, L):                                   # E[time on k before j completes]/(w_k) for r_j = 1, r_k = e^v
    def F(y): return math.exp(y) if y <= 0 else (1+y+y*y/2 if y <= L else 1+L+L*L/2+(1+L)*(y-L))   # integral of Ghat
    return math.exp(v)*(F(L-v)-F(-v))/L**2
def expected(w, p, L):
    r = [math.log(a/b) for a, b in zip(p, w)]; n = len(w)
    return sum(w[j]*p[j]*(1+1/L) for j in range(n)) + sum(w[j]*w[k]*math.exp(r[j])*h(r[k]-r[j], L) for j in range(n) for k in range(n) if j != k)
def opt(w, p):
    t = s = 0
    for a, b in sorted(zip(p, w), key=lambda x: x[0]/x[1]): t += a; s += b*t
    return s
def run(w, p, L, rng):                         # simulate the algorithm; probes shorter than 1e-9 are added in closed form
    n = len(w); th = [rng.uniform(0, L) for _ in w]; t = 0; ev = []
    lo = -21.0
    for j in range(n):
        s = th[j] + L*math.ceil((lo-th[j])/L); t += w[j]*math.exp(s)/(math.exp(L)-1)
        while True:
            ev.append((s, j)); 
            if w[j]*math.exp(s) >= p[j]: break
            s += L
    cost = 0
    for s, j in sorted(ev):
        d = min(w[j]*math.exp(s), p[j]); t += d
        if w[j]*math.exp(s) >= p[j]: cost += w[j]*t
    return cost
def run2(w, p, L, g, m, rng):                  # m machines, recall factor g (an interrupted job with progress y keeps g*y)
    n = len(w); M = [rng.randrange(m) for _ in w]; cost = 0
    for i in range(m):
        t = 0; ev = []
        for j in range(n):
            if M[j] != i: continue
            s = rng.uniform(0, L); s += L*math.ceil((-21.0-s)/L); t += w[j]*math.exp(s)/(math.exp(L)-1)*(1-g)
            while True:
                ev.append((s, j))
                if w[j]*math.exp(s) >= p[j]: break
                s += L
        for s, j in sorted(ev):
            t += min(w[j]*math.exp(s), p[j]) - g*w[j]*math.exp(s-L)
            if w[j]*math.exp(s) >= p[j]: cost += w[j]*t
    return cost
def expected2(w, p, L, g, m, K=40000):
    r = [a/b for a, b in zip(p, w)]; lo, hi = -18.0, math.log(max(r))+L+1; d = (hi-lo)/K; I = 0
    for i in range(K):
        s = lo+(i+.5)*d; es = math.exp(s); U = sum(b*min(1, max(0, (math.log(a)+L-s)/L)) for a, b in zip(r, w))
        T = sum(b*((min(es, a) - g*es*math.exp(-L)) if a > es*math.exp(-L) else 0) for a, b in zip(r, w))/L; I += U*T*d
    J = (1-math.exp(-L)*(1+L))/L**2; W = sum(a*b for a, b in zip(p, w))
    return W*(1+(1-g)/L) + (I - W*((1-g*math.exp(-L))/L + .5 - g*J))/m
def cg(L, g): return 4*(math.exp(L/2)-1)*(2-(1+g)*math.exp(-L/2))/L**2
if __name__ == '__main__':
    rng = random.Random(5); L = 2.63
    for _ in range(4):
        n = rng.randint(1, 5); w = [math.exp(rng.uniform(-1, 1)) for _ in range(n)]; p = [math.exp(rng.uniform(-1, 4)) for _ in range(n)]
        N = 60000; m = [run(w, p, L, rng) for _ in range(N)]; av = sum(m)/N; sd = (sum((x-av)**2 for x in m)/N/N)**.5; E = expected(w, p, L)
        print('n', n, 'MC %.4f +- %.4f' % (av, sd), 'formula %.4f' % E, 'ratio', round(E/opt(w, p), 4)); assert abs(av-E) < 5*sd; assert E <= c(L)*opt(w, p)
    for M in (4, 10, 20, 40):                  # R(t) = e^{-t/2} on [0, M]: mass w at level r, weights infinitesimal (diagonal ignored)
        K = 600; d = M/K; t = [(i+.5)*d for i in range(K)]; w = [math.exp(-x/2)*d/2 for x in t]; w[-1] += math.exp(-M/2)
        A = sum(w[j]*w[k]*math.exp(t[j])*h(t[k]-t[j], L) for j in range(K) for k in range(K)); O = sum(w[j]*w[k]*math.exp(min(t[j], t[k])) for j in range(K) for k in range(K))/2
        print('power law, log-range', M, 'ratio', round(A/O, 4), 'c(L)', round(c(L), 6))
    L = iv.mpf('2.63'); v = 4*(iv.exp(L/2)-1)*(2-iv.exp(-L/2))/L**2; print('c(2.63) in', v); assert v.b < 2.7284
    print('min of c on a grid', min((c(x/1000), x/1000) for x in range(1500, 4000)))
    for g, m in ((0, 3), (0.5, 1), (0.5, 2), (1, 2)):
        n = 5; w = [math.exp(rng.uniform(-1, 1)) for _ in range(n)]; p = [math.exp(rng.uniform(-1, 4)) for _ in range(n)]; N = 60000
        x = [run2(w, p, L if False else 2.63, g, m, rng) for _ in range(N)]; av = sum(x)/N; sd = (sum((y-av)**2 for y in x)/N/N)**.5; E = expected2(w, p, 2.63, g, m)
        print('recall', g, 'machines', m, 'MC %.4f +- %.4f' % (av, sd), 'formula %.4f' % E); assert abs(av-E) < 5*sd + 1e-3*E
    L2 = iv.mpf('2.74'); c2 = 4*(iv.exp(L2/2)-1)*(2-iv.exp(-L2/2))/L2**2; e2 = c2/2+1+1/L2; print('machines, L = 2.74:', c2, e2); assert c2.b < 2.7306 and e2.b < 2.7306
    print('recall: (g, best ratio here, best randomised b-scaling)', [(g/10, round(min(cg(x/100, g/10) for x in range(5, 500)), 4),
        round(min(((1-g/10)*math.exp(x/200)+2*math.exp(x/100)-1-g/10)/(math.exp(x/200)*x/100) for x in range(5, 500)), 4)) for g in range(0, 11, 2)])
