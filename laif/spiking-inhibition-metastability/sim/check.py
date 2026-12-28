"""Binary GL model, total leakage, complete interaction, N_E excitatory (+a) and N_I inhibitory (-b) neurons.
U_i = S - H_i, active iff H_i < S. Checks for proofs/PROOFS.md. Run: python check.py [main|rate|is]"""
import numpy as np, math, sys
from numba import njit
from scipy.optimize import minimize_scalar

@njit
def seed(s): np.random.seed(s)

@njit
def run(N, NE, a, b, g, u, tmax):
    """extinction time (or tmax) from U_i = u for all i"""
    H = np.zeros(N, np.int64); S = u; t = 0.0; r = 1/(1+g); act = N
    while t < tmax:
        t += np.random.exponential(1/(N*(1+g)))
        i = np.random.randint(N)
        if np.random.random() < r:
            if H[i] < S:
                S += a if i < NE else -b
                H[i] = S
                act = np.sum(H < S)
        else:
            if H[i] < S: act -= 1
            H[i] = S
        if act == 0: return t
    return tmax

@njit
def many(N, NE, a, b, g, u, tmax, n):
    return np.array([run(N, NE, a, b, g, u, tmax) for _ in range(n)])

@njit
def interval_check(N, NE, a, b, g, steps):
    """Lemma 4: from a random bad state, before a record max H never rises, min H never falls. Returns (violations, exit kind, time)."""
    H = np.random.randint(-3*N, 3*N, N); S = np.random.randint(-3*N, 3*N); t = 0.0; bad = 0
    M = H.max(); m = H.min()
    if S <= m: return bad, 0, t
    if S > M: return bad, 1, t
    for _ in range(steps):
        t += np.random.exponential(1/(N*(1+g))); i = np.random.randint(N)
        if np.random.random() < 1/(1+g):
            if H[i] >= S: continue
            S += a if i < NE else -b
        H[i] = S
        others = 0
        for j in range(N): others += (H[j] >= S)
        if others == N: return bad, 0, t
        if others <= 1: return bad, 1, t
        M2 = H.max(); m2 = H.min(); bad += (M2 > M) + (m2 < m); M = M2; m = m2
    return bad, 2, t

@njit
def coalesce(N, NE, a, b, g, tmax):
    """two copies, same clocks, different starts: first time all potentials agree; also max/mean number of inactive neurons"""
    HX = np.zeros(N, np.int64); SX = N; HY = np.random.randint(-3*N, 0, N); SY = 0; t = 0.0; n = 0; tot = 0; mx = 0
    while t < tmax:
        t += np.random.exponential(1/(N*(1+g))); i = np.random.randint(N)
        w = a if i < NE else -b
        if np.random.random() < 1/(1+g):
            if HX[i] < SX: SX += w; HX[i] = SX
            if HY[i] < SY: SY += w; HY[i] = SY
        else: HX[i] = SX; HY[i] = SY
        k = np.sum(HX >= SX); n += 1; tot += k; mx = max(mx, k)
        if np.all(HX - SX == HY - SY): return t, tot/n, mx
    return tmax, tot/n, mx

def J(p, a, b, g):
    r = 1/(1+g); q = 1-p
    f = lambda s: p*math.log(1-r+r*math.exp(-a*s)) + q*math.log(1-r+r*math.exp(b*s))
    return -minimize_scalar(f, bounds=(0, 40), method="bounded").fun

@njit
def one(N, NE, g, e, f, maxr):
    r = 1/(1+g); off = 12*N; head = -np.ones(24*N, np.int64); nxt = -np.ones(N, np.int64); prv = -np.ones(N, np.int64)
    H = np.full(N, off); S = off + N
    for _ in range(int(10*N*(1+g))):               # typical state under the true law
        i = np.random.randint(N)
        if np.random.random() < r:
            if H[i] < S: S += 1 if i < NE else -1; H[i] = S
        else: H[i] = S
    act = np.zeros(N, np.int64); pos = -np.ones(N, np.int64); k = 0
    for i in range(N):
        h = H[i]; nxt[i] = head[h]
        if head[h] >= 0: prv[head[h]] = i
        head[h] = i
        if h < S: act[k] = i; pos[i] = k; k += 1
    lw = 0.0; n = 0; S0 = S
    while k > 0 and n < maxr:
        i = act[np.random.randint(k)]; pr = e if i < NE else f; n += 1
        # unlink i and remove it from the active list
        if prv[i] >= 0: nxt[prv[i]] = nxt[i]
        else: head[H[i]] = nxt[i]
        if nxt[i] >= 0: prv[nxt[i]] = prv[i]
        k -= 1; j = act[k]; act[pos[i]] = j; pos[j] = pos[i]; pos[i] = -1
        if np.random.random() < pr:
            lw += math.log(r/pr)
            if i < NE:
                j = head[S]; S += 1                # H = S_old becomes active
                while j >= 0: act[k] = j; pos[j] = k; k += 1; j = nxt[j]
            else:
                S -= 1; j = head[S]                # H = S_new becomes inactive
                while j >= 0:
                    k -= 1; l = act[k]; act[pos[j]] = l; pos[l] = pos[j]; pos[j] = -1; j = nxt[j]
        else: lw += math.log((1-r)/(1-pr))
        H[i] = S; prv[i] = -1; nxt[i] = head[S]
        if head[S] >= 0: prv[head[S]] = i
        head[S] = i
    assert k == int(np.sum(H < S))
    return (lw if k == 0 else -np.inf), n, S-S0

def sec_main():
    seed(1)
    # J: dual formula against the primal minimum
    for p, a, b, g in [(.8,1,1,1.),(.8,1,2,.5),(.6,1,1,2.)]:
        r = 1/(1+g); q = 1-p; kl = lambda x: (x*np.log(np.maximum(x,1e-300)/r) + (1-x)*np.log(np.maximum(1-x,1e-300)/(1-r)))
        f = np.linspace(1e-9, 1, 400001); e = np.minimum(r, b*q*f/(a*p)); prim = (p*kl(e)+q*kl(f)).min()
        assert abs(prim-J(p,a,b,g)) < 1e-6 and prim < p*math.log((1+g)/g); print("J", p,a,b,g, round(prim,5), "p log((1+g)/g)", round(p*math.log((1+g)/g),5))
    print("-- exponential law and growth (a=b=1, 20% inhibitory, gamma=2, start u=N)")
    old = None
    for N in (10, 20, 30, 40, 50):
        x = many(N, 4*N//5, 1, 1, 2., N, 1e9, 1500 if N < 50 else 500); m = x.mean(); y = np.sort(x/m); n = len(y)
        ks = np.abs(np.arange(1, n+1)/n - (1-np.exp(-y))).max()
        print(N, "mean", round(m,2), "cv", round(x.std()/m,3), "KS", round(ks,3), "slope", None if old is None else round(math.log(m/old)/10,4), "J", round(J(.8,1,1,2.),4)); old = m
    print("-- start u=1: P(early death) against the walk ruin probability (q/p)^u; Table of threshold")
    for p in (.8, .6, .5, .4):
        N = 400; x = many(N, int(p*N), 1, 1, .5, 1, 20., 1000)
        print(p, "P(tau<20)", (x < 20).mean(), "ruin", min(1, (1-p)/p), "median N tau of dead", round(np.median(x[x<20])*N, 2))
    print("-- b=2,a=1: threshold p=2/3")
    for p in (.8, .7, .62, .5):
        N = 400; x = many(N, int(p*N), 1, 2, .5, 1, 20., 500); print(p, "P(tau<20)", (x<20).mean())
    print("-- Lemma 4")
    for p in (.8, .5, .3):
        R = [interval_check(40, int(40*p), 1, 2, .5, 10**6) for _ in range(300)]
        assert all(v[0] == 0 and v[1] != 2 for v in R); print(p, "violations 0, exits down/up", sum(v[1]==0 for v in R), sum(v[1]==1 for v in R), "max time", round(max(v[2] for v in R),1))
    print("-- coalescence of two copies, 20% inhibitory")
    for N in (50, 100, 200, 400):
        R = np.array([coalesce(N, 4*N//5, 1, 1, 1., 1e4) for _ in range(20)]); print(N, "median/max time", R[:,0].round(1)[np.argsort(R[:,0])][[10,-1]], "mean inactive", R[:,1].mean().round(2), "max inactive", R[:,2].max())

def sec_rate():
    """growth rate against J, ruin probability for a=1, b=2 near the threshold"""
    seed(2)
    for p, g, Ns, n in [(.7, 2., (20,40,60,80,100,120,140), 600), (.6, 1., (50,100,150,200,250), 500)]:
        old = None
        for N in Ns:
            m = many(N, round(p*N), 1, 1, g, N, 1e9, n).mean()
            if old: 
                d = (math.log(m)-old[1])/(N-old[0]); print(p, g, N, "mean", round(m,1), "slope", round(d,4), "+-", round(1.42/math.sqrt(n)/(N-old[0]),4), "J", round(J(p,1,1,g),4), "logmean/N", round(math.log(m)/N,4))
            old = (N, math.log(m))
    x = many(4000, 2800, 1, 2, .5, 1, 2., 300); print("p=.7 b=2 N=4000: P(tau<2)", (x<2).mean(), "ruin 1-(p-2q)/p =", round(1-.1/.7,4))

def sec_is():
    """Death within one excursion from a typical state, a=b=1, the spike probability tilted at every ring of an active neuron.
The mean of -(1/N) log(likelihood ratio) bounds -(1/N) log P(death) from above (Jensen) and should decrease towards J. O(1) per ring: neurons are kept in linked lists by reset level H."""
    seed(3)
    for p, g in [(.7, 2.), (.8, 2.)]:
        r = 1/(1+g); q = 1-p
        s = minimize_scalar(lambda s: p*math.log(1-r+r*math.exp(-s))+q*math.log(1-r+r*math.exp(s)), bounds=(0,20), method="bounded").x
        for N, n in [(1000, 40), (10**4, 10), (10**5, 4), (10**6, 1)]:
            rows = []
            for m in (1.0, 1.02, 1.05, 1.1, 1.2):
                e = r*math.exp(-s*m)/(1-r+r*math.exp(-s*m)); f = r*math.exp(s*m)/(1-r+r*math.exp(s*m))
                R = np.array([one(N, round(p*N), g, e, f, 6*N) for _ in range(n)]); rows.append((-R[:,0].mean()/N, m, R[:,1].mean()/N))
            c, m, k = min(rows)
            print(p, g, N, "mean -log(weight)/N", round(c,4), "tilt", m, "rings/N", round(k,3), "J", round(J(p,1,1,g),4), "excess*N^(1/3)", round((c-J(p,1,1,g))*N**(1/3),3), flush=True)

if __name__ == "__main__":
    {"main": sec_main, "rate": sec_rate, "is": sec_is}[sys.argv[1] if len(sys.argv) > 1 else "main"]()
