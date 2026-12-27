"""Checks for proofs/DISTANCE.md. One core, seeds fixed. Asserts fail if a lemma is false."""
import math, resource, time
from fractions import Fraction as F
import numpy as np
from math import erf, sqrt, log
rng = np.random.default_rng(1); t0 = time.time()

def trains(G, th):
    """G: (..., T) cumulated input. Returns spikes 0/1: s_t=1 iff G_t >= th*(N+1)."""
    N = np.zeros(G.shape[:-1]); out = np.zeros(G.shape, dtype=np.int8)
    for t in range(G.shape[-1]):
        out[..., t] = G[..., t] >= th*(N+1); N += out[..., t]
    return out

# 1 recursion of [1] (exact rationals) = Lemma 1 closed form; patterns e_r of the first layer
for T in range(1, 9):
    for a in range(-20, 41):
        I, th = F(a, 13), F(3, 4)
        u, s, N = F(0), -1, 0
        for t in range(1, T+1):
            u = u + I - th/2*(s+1); s = 1 if u >= th else -1; N += s == 1
            assert N == (0 if I < 0 else min(t, math.floor(t*I/th)))
    for r in range(1, T+1):
        for sg in (1, 99):
            e = F(sg, 100*T*T)
            hi = [min(t, math.floor(t*(F(1, r)+e))) for t in range(1, T+1)]
            lo = [min(t, math.floor(t*(F(1, r)-e))) for t in range(1, T+1)]
            assert [p-q for p, q in zip(hi, lo)] == [int(t % r == 0) for t in range(1, T+1)]
# patterns e_t0 of deeper layers, random points of the box
for T in range(1, 7):
    for k in range(T):
        g = np.where(np.arange(T) < k, 0., 1.5) + rng.uniform(-.25, .25, (2000, T))
        g2 = np.where(np.arange(T) < k, 0., 1.5) + rng.uniform(-.25, .25, (2000, T))
        g[:, k] = 1-rng.uniform(1e-9, .25, 2000); g2[:, k] = 1+rng.uniform(0, .25, 2000)
        d = trains(g2, 1).cumsum(1).astype(int)-trains(g, 1).cumsum(1)
        assert (d == np.eye(T, dtype=int)[k]).all()
print("1 closed form and crossing patterns: exact, ok")

# 2 crossing lemma, by quadrature over the angle
c0 = 2/math.pi*(3/math.e)**1.5; worst = 0
phi = (np.arange(20000)+.5)/20000*2*np.pi
for _ in range(3000):
    A, B = rng.normal(size=(2, 2))*10**rng.uniform(-2, 2)
    if rng.random() < .6: B = A+rng.normal(size=2)*np.linalg.norm(A)*10**rng.uniform(-2, 0)
    e = np.array([np.cos(phi), np.sin(phi)])
    q = [np.where(g > 0, np.exp(-.5/np.maximum(g, 1e-9)**2), 0) for g in (A@e, B@e)]   # level a=1
    worst = max(worst, np.abs(q[0]-q[1]).mean()/np.linalg.norm(A-B))
assert worst <= c0 < .74
print(f"2 crossing lemma: worst P/(tau/a) = {worst:.3f} <= {c0:.3f}")

# 3 one layer, two outputs: D sqrt(log n/n) against Delta/2
def cnt(I, T, th): return np.where(I < 0, 0, np.minimum(T, np.floor(T*I/th)))
def Delta(p, T, th):
    """distance to the other region, both given as unions of rectangles (count1=a, count2=b)"""
    ed = [(-np.inf, th/T)]+[(th*m/T, th*(m+1)/T) for m in range(1, T)]+[(th, np.inf)]
    c = cnt(p, T, th); lab = c[1] > c[0]; best = np.inf
    for a, (l1, h1) in enumerate(ed):
        for b, (l2, h2) in enumerate(ed):
            if (b > a) != lab:
                best = min(best, math.hypot(max(l1-p[0], 0, p[0]-h1), max(l2-p[1], 0, p[1]-h2)))
    return best
for T, th in ((1, 1.), (4, 1.), (4, 3.)):
    for n in (2**12, 2**19):
        rat, viol = [], 0
        for _ in range(12):
            g = rng.normal(size=(n, 2)).astype(np.float32); I = g.sum(0, dtype=float)/sqrt(n)
            lab = cnt(I[1], T, th) > cnt(I[0], T, th); De = Delta(I, T, th); D = n
            m = int(4*(De+1)*sqrt(n)/sqrt(log(n)))+10; m = min(m, n-1); lbD = 1
            for a in np.arange(32)/32*2*np.pi:
                v = np.array([np.cos(a), np.sin(a)]); pr = g@v.astype(np.float32)
                ix = np.argpartition(-pr, m)[:m]; ix = ix[np.argsort(-pr[ix])]
                J = I-2/sqrt(n)*np.cumsum(g[ix].astype(float), 0)
                f = np.nonzero((cnt(J[:, 1], T, th) > cnt(J[:, 0], T, th)) != lab)[0]
                if len(f): D = min(D, f[0]+1)
            # rigorous direction: every S satisfies |sum_S g| <= sum of the h largest norms
            top = np.sort(np.linalg.norm(g, axis=1))[::-1][:m].cumsum()*2/sqrt(n)
            assert D >= np.searchsorted(top, De-1e-6)+1 or De < 1e-6
            h = np.searchsorted(np.sqrt(2*np.log(np.e*n/np.arange(1, m+1)))*np.arange(1, m+1)*2/sqrt(n), De)+1
            rat.append((D/(De/2*sqrt(n/log(n))), D/h))
        r = np.median(rat, 0)
        print(f"3 T={T} th={th} n={n}: median D/(Delta/2 sqrt(n/log n)) = {r[0]:.2f}, D/(finite-n form) = {r[1]:.2f}")
        assert .5 < r[0] < 2

# 4 hidden layers: Gram matrices Gamma_l of the spike differences scale like (d/n)^(2^-l), all eigenvalues.
# 4a finite width: explicit bound delta_l <= 2 K sqrt(delta_(l-1)). 4b expectation given the previous layer, small d/n
# (at d/n near 0.06 the shift exceeds the spacing th/T, neurons cross several thresholds and the power law is not yet visible).
T, th, n = 3, 1., 4000
K = max(1, .74*T*(T+1)*sum(1/m for m in range(1, T+1))/th)
cum = lambda G: (2*trains(G, th)-1).cumsum(-1).astype(float)
W = [rng.normal(size=(n, n)).astype(np.float32)/sqrt(n) for _ in range(2)]
def hidden(y):
    A = np.outer(y, np.arange(1, T+1)).astype(np.float32); out = []
    for w in W: A = cum(w@A).astype(np.float32); out.append(A)
    return out
x = np.ones(n, np.float32); hx = hidden(x); q = 0
for d in (1, 16, 256):
    y = x.copy(); y[rng.choice(n, d, False)] *= -1; pre = d/n
    for p, r in zip(hx, hidden(y)):
        de = (p != r).any(1).mean(); assert de <= 2*K*sqrt(pre); q = max(q, de/(2*K*sqrt(pre))); pre = de
print(f"4a finite width: largest delta_l/(2K sqrt(delta_(l-1))) = {q:.3f}")
del W
nus = np.array([1e-6, 1e-5, 1e-4, 1e-3]); EV = {1: [], 2: []}
tt = np.arange(1, T+1); s = np.linspace(-6, 6, 400001); ws = np.exp(-s*s/2); ws /= ws.sum()
z = np.linspace(-4, 4, 81); wz = np.exp(-z*z/2); wz /= wz.sum()
for nu in nus:
    C = np.zeros((2*T, 2*T))
    for zz, w in zip(z, wz):                            # layer 1, quadrature over S and D
        S = s*sqrt(1-nu); a, b = cum((S-zz*sqrt(nu))[:, None]*tt), cum((S+zz*sqrt(nu))[:, None]*tt)
        M = np.hstack([a, b-a]); C += w*(M*ws[:, None]).T@M
    EV[1].append(np.linalg.eigvalsh(C[T:, T:])[[0, -1]])
    Q = np.zeros((T, T))                                # layer 2, Monte Carlo with that covariance
    for _ in range(4):
        G = rng.normal(size=(500000, 2*T))@np.linalg.cholesky(C+1e-14*np.eye(2*T)).T
        De = cum(G[:, :T]+G[:, T:])-cum(G[:, :T]); Q += De.T@De/2e6
    EV[2].append(np.linalg.eigvalsh(Q)[[0, -1]])
for l in (1, 2):
    e = np.array(EV[l]); no = e/nus[:, None]**(2.**-l)
    sl = [np.polyfit(np.log(nus), np.log(e[:, j]), 1)[0] for j in (0, 1)]
    print(f"4b layer {l}: slopes min/max eigenvalue {sl[0]:.3f} {sl[1]:.3f} (theory {2.**-l}); normalised in [{no.min():.3f},{no.max():.2f}]")
    assert max(abs(v-2.**-l) for v in sl) < .05

# 5 steering step of the vector Sudakov lemma, random and worst-case increments
for _ in range(400):
    d = int(rng.integers(2, 7)); a, R = 1., float(rng.uniform(1, 4)); k = int(100*R*R); E = R*R/(a*sqrt(k))
    u = rng.normal(size=d); u *= rng.random()*a*sqrt(k)/2/np.linalg.norm(u); U = np.zeros(d)
    for i in range(k):
        lam = u-U; lam = lam/np.linalg.norm(lam) if np.linalg.norm(lam) > 0 else np.eye(d)[0]
        p = rng.normal(size=d); p -= p@lam*lam; p /= np.linalg.norm(p)+1e-12
        U += (a*lam+sqrt(R*R-a*a)*p)/sqrt(k)
    assert np.linalg.norm(u-U) <= 2*E+1e-9
print("5 steering bound 2R^2/(a sqrt k): ok")

# 6 illustration, T=1: flips needed by greedy search to lower the output potential by 1
def greedy(n, L):
    if L == 1:
        g = -np.sort(-rng.normal(size=n)); return int(np.searchsorted(2/sqrt(n)*g.cumsum(), 1.))+1
    w = rng.normal(size=(n, n)).astype(np.float32)/sqrt(n); v = rng.normal(size=n).astype(np.float32)*2/sqrt(n)
    I = w.sum(1); st = v@(I >= 1); used = np.zeros(n, bool)
    for h in range(1, n):
        val = np.concatenate([v@((I[:, None]-2*w[:, i:i+500]) >= 1) for i in range(0, n, 500)])
        val[used] = np.inf; i = int(val.argmin()); used[i] = True; I = I-2*w[:, i]
        if val[i] <= st-1: return h
ns = (250, 500, 1000, 2000, 4000); res = {}
for L in (1, 2):
    res[L] = [np.mean([greedy(n, L) for _ in range(40 if L == 1 else (3 if n > 2000 else 8))]) for n in ns]
    print(f"6 L={L}: greedy flips {[round(float(q), 1) for q in res[L]]} for n={ns}, slope {np.polyfit(np.log(ns), np.log(res[L]), 1)[0]:.2f}")
assert res[2][-1] < res[1][-1]
print(f"all ok, {time.time()-t0:.0f} s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6:.0f} MB")
