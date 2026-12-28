"""Independent checks. Dynamics coded from eq. (7) of the source, on potentials U."""
import numpy as np, scipy.linalg as sl, random
from math import e, log, exp, sqrt, ceil
rng = np.random.default_rng(5); random.seed(5)

def digraph(N, p, sym):
    W = rng.random((N, N)) < p
    if sym: W = np.triu(W, 1); W = W | W.T
    np.fill_diagonal(W, False); return W                      # W[i,j]: i -> j

def gen(W, g):                                                # forward generator on active sets, via potentials
    N = len(W); Q = np.zeros((1 << N, 1 << N)); pw = 1 << np.arange(N)
    for x in range(1 << N):
        u = (x >> np.arange(N)) & 1
        for i in range(N):
            if u[i]:                                          # phi(u) = 1_{u>0}
                y = u + W[i]; y[i] = 0; z = u.copy(); z[i] = 0
                for r, k in ((1., y), (g, z)):
                    Q[x, ((k > 0) * pw).sum()] += r; Q[x, x] -= r
    return Q

def dual(W, g):
    N = len(W); Q = np.zeros((1 << N, 1 << N)); out = [sum(1 << int(j) for j in np.flatnonzero(r)) for r in W]
    for x in range(1 << N):
        for i in range(N):
            o = x & ~(1 << i); y = o | ((1 << i) if out[i] & x else 0)
            Q[x, y] += 1; Q[x, o] += g; Q[x, x] -= 1 + g
    return Q

# 1 duality (also directed), upper bound, max at V, submultiplicativity, no-spike probability v^|A|
N = 7; X = np.arange(1 << N); meet = (X[:, None] & X[None]) != 0; size = np.array([bin(x).count("1") for x in X])
for sym in (True, False):
    for p, g in ((.15, .4), (.4, 1.), (.8, 3.)):
        W = digraph(N, p, sym); Q = gen(W, g); v = g/(1+g)
        P = sl.expm(1.3*Q); assert abs(P @ meet - (sl.expm(1.3*dual(W, g)) @ meet).T).max() < 1e-10
        E = np.linalg.solve(-Q[1:, 1:], np.ones(len(X)-1))
        assert E.max() <= E[-1]+1e-9 and E[-1] <= 4/(1+g)*log(N)*v**-N
        G = lambda t: 1 - sl.expm(t*Q)[:, 0]
        assert G(2.)[-1] <= G(1.)[-1]**2 + 1e-12
        assert (1-G(60.)[1:] >= v**size[1:]-1e-9).all()       # pi_A <= 1-v^|A| on EVERY graph
print("1 duality directed/undirected, upper bound, pi_A <= 1-v^|A| on every graph: ok")

# 2 constants
for g in (.05, .3, 1., 3., 20.):
    s = 1/(1+g); v = 1-s; th = 1/(4*(2+g)); ep = th/2; M = 24*(1+g); x = 4*e*(M+1)
    c1 = x**-1.5*(2*e)**-.5; al = c1/(M+1); k = ceil(4/ep)
    y = 1/2.8; assert .7*(1-y+y*log(y)) >= .19 > 1/6
    assert x*c1 <= 1/e and abs(e*x**3*c1**2-.5) < 1e-9 and c1 <= 1/(4*(M+1)) and al < min(.01, th)
    q = 1-1/e; assert q*(1-.5/q)**2/2 >= .013 and (1/e)*(1-e/3)**2/2 >= .0016
    assert M*s/2-1 >= 11-1e-9 and M/3-1 >= 7/s and 1-exp(-1/k) >= ep/5 and .98/3*s >= th > ep
    assert s*s/1000 <= s/100*s*e**-2 and .63*s/4 >= s/100 and 1/e/4 >= s/100
    D = 80/(al*s*ep**2)                                       # (D) from Lemma 4 (i)
    # cheaper: c1' = 1/(e^2 x), and one full slot before the delta slot; (G3) with entropies instead of 3^N
    al2 = 1/(e*e*x*(M+1)); a = s*al2/2; b = .1
    D2 = log(e/a)/b + log(e/b)/a; aa = D2/(8*(M+1)); assert log(2*e/(al2*(M+1)))-2*aa < 0
    # threshold where the lower bound of Theorem 1 becomes nontrivial (needs only G4)
    def expo(d): h = 16*log(d)/d; L = log(1/h); return h*(1/g+2*L/g+4+log(1/(v*h)))
    d = 200.
    while 16*log(d)/d > .25 or expo(d) > log(1/v): d *= 1.05
    n = 10.                                                   # log N from which N(1-c3)^(attempts) < 1
    while s*s/1000*n**3/(n/log(2)+5) < n: n *= 1.05
    print(f"2 gamma={g}: D={D:.1e}, cheap D={D2:.1e}, Thm 1 lower bound nontrivial from d={d:.0f}, N*kappa1<1 needs log N > {n:.0f}")

# 3 exact law: P(tau^A > t E) against pi_A e^{-t}, complete graph N=11 as chain (counts), all |A|
N = 24; g = 1.; Q = np.zeros((N+1, N+1))
for i in range(1, N+1):
    Q[i, N-1] += i; Q[i, i-1] += g*i; Q[i, i] -= (1+g)*i
E = np.linalg.solve(-Q[1:, 1:], np.ones(N)); piA = 1-sl.expm(30*Q)[:, 0]; w = 0
for t in (.2, .5, 1., 2.): w = max(w, abs((1-sl.expm(t*E[-1]*Q)[:, 0]-piA*exp(-t))[1:]).max())
dev = abs(piA[1:]-(1-.5**np.arange(1, N+1))).max(); assert w < .01 and dev < .06
print("3 complete graph N=24: sup |P(tau^A>tE)-pi_A e^-t| =", round(w, 5), " sup|pi_A-(1-v^|A|)| =", round(dev, 4))

# 4 simulation: inactive fraction ~ (1+g)/d, and max over windows of the time average (literal P.2)
def run(W, g, T, R):
    N = len(W); nb = [sum(1 << int(j) for j in np.flatnonzero(r)) for r in W]; x = (1 << N)-1; s = 1/(1+g)
    k = int(np.argmin(W.sum(1) + 99*(W.sum(1) < 3))); t = 0; act = 0; occ = np.zeros(int(T/R)+1); tot = N*(1+g)
    while t < T:
        dt = random.expovariate(tot); act += dt*bin(x).count("1"); occ[int(t/R)] += dt*(x >> k & 1); t += dt
        i = int(random.random()*N)
        if x >> i & 1:
            x &= ~(1 << i)
            if random.random() < s: x |= nb[i]
        assert x
    return 1-act/t/N, occ[:-1]/R, int(W[k].sum())
for N, p in ((60, .2), (60, .5)):
    W = digraph(N, p, True); d = W.sum()/N; fr, o, dk = run(W, 1., 12000., 12.)
    m = o.mean(); print(f"4 N={N} d={d:.1f}: inactive {fr:.4f}, (1+g)/d={2/d:.4f}; neuron of degree {dk}: mean {m:.3f},"
          f" max dev of window mean, first 10 / 100 / 1000 windows: {[round(float(abs(o[:n]-m).max()),3) for n in (10,100,1000)]}")
    assert abs(fr*d/2-1) < .35 and abs(o-m).max() > 2*abs(o[:10]-m).mean()

# 5 pi_A on G(N,p) with isolated vertices (d < log N): |A| large inside V\H is not enough
N = 3000; W = digraph(N, 3/N, True); iso = np.flatnonzero(W.sum(1) == 0); assert len(iso) > 60
print("5 N=3000 d=3: isolated", len(iso), "-> started there extinction is a maximum of Exp(1+g), never metastable")
print("all asserts passed")
