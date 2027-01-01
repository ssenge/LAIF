"""Asserts for proofs/PROOFS.md. Run: nice -n 15 python check.py  (one core, under two minutes)."""
import math, random, time
import numpy as np
rng = np.random.default_rng(1); T0 = time.time()
phi = lambda s, p: np.sign(s)*np.abs(s)**(p-1)

def pmean(y, p):
    y = np.asarray(y, float)
    if p == 2: return y.mean()
    lo, hi = y.min(), y.max()
    for _ in range(60):
        m = .5*(lo+hi)
        if phi(y-m, p).sum() > 0: lo = m
        else: hi = m
    return .5*(lo+hi)

def solve(adj, B, p, lam, b=None, tol=1e-11):
    """Solution of u = lam + S u off B, u = b on B, by Gauss-Seidel from below/h."""
    n = len(adj); u = np.zeros(n); I = [x for x in range(n) if x not in B]
    if b is not None:
        for x in B: u[x] = b[x]
    for _ in range(200000):
        d = 0
        for x in I:
            new = lam+pmean(u[adj[x]], p); d = max(d, abs(new-u[x])); u[x] = new
        if d < tol*max(1, abs(u).max()): return u
    raise RuntimeError

def rgraph(n, q):
    adj = [set() for _ in range(n)]
    for i in range(1, n):
        j = int(rng.integers(i)); adj[i].add(j); adj[j].add(i)
    for i in range(n):
        for j in range(i):
            if rng.random() < q: adj[i].add(j); adj[j].add(i)
    return [sorted(a) for a in adj]
def diam(adj):
    D = 0
    for s in range(len(adj)):
        d = {s: 0}; Q = [s]
        for x in Q:
            for y in adj[x]:
                if y not in d: d[y] = d[x]+1; Q.append(y)
        D = max(D, max(d.values()))
    return D
A_ = lambda p: (p-1)*6**(p-2) if p >= 2 else 6/(p-1)
K_ = lambda p: math.e+6/(p-1) if p < 2 else (p-1)*6**(p-2)+math.exp(p-1)
L_ = lambda p: max(p-1, 1, math.log(A_(p)+1))

# 1. Lemma 1 (polynomial increment bound), Lemma 2 (multiplicative comparison)
for p in (1.2, 1.5, 2, 3, 4.5):
    z = rng.normal(size=200000)*10**rng.uniform(-2, 2, 200000); g = 10**rng.uniform(-3, 3, 200000)
    assert (phi(z+g, p)-phi(z, p) <= A_(p)*(1+g)**max(p-1, 1)*(phi(z, p)-phi(z-1, p))*(1+1e-6)+1e-9*np.abs(z+g)**(p-1)).all()
    for _ in range(300):
        d = int(rng.integers(1, 7)); W = 10**rng.uniform(0, 2); gg = W*(1+rng.random(d)); m = pmean(gg, p)
        if m+1 > 2*W: continue
        k = 8*W*L_(p); be = phi(gg-m, p)-phi(gg-m-.5, p); al = be/be.sum()
        r = np.exp(rng.normal(size=d)*10**rng.uniform(-3, 1))
        N = np.exp(np.logaddexp.reduce(np.log(al)+k*np.log(r))/k)            # N^{1/k}
        assert pmean(gg*r, p) <= (m+1)*math.exp(-L_(p)/k)*N*(1+1e-9)
    for _ in range(300):                                    # Lemma 4 of PROOFS_FINITE_P.md, scaled by s
        d = int(rng.integers(1, 7)); y = rng.normal(size=d)*10**rng.uniform(-2, 2); z = y-pmean(y, p)
        s = 10**rng.uniform(-3, 1); st = max(1, p-1); be = phi(z/s, p)-phi(z/s-st, p); h = rng.normal(size=d)*10**rng.uniform(-2, 2)
        assert pmean(z+h, p) <= s*(math.log(K_(p))+np.logaddexp.reduce(np.log(be/be.sum())+h/s))+1e-8*(1+abs(h).max()+abs(z).max())
print("lemmas ok", round(time.time()-T0, 1))

# 2. W <= C|E|Diam for p >= 2, torsion comparison, general boundary bound D <= C n|E| lam
for it in range(25):
    adj = rgraph(int(rng.integers(4, 9)), rng.choice([0, .2, .5])); n = len(adj); E = sum(map(len, adj))//2
    B = set(rng.choice(n, int(rng.integers(1, 3)), replace=False).tolist()); D = diam(adj)
    for p in (1.5, 2, 3, 5):
        w = solve(adj, B, p, 1.)
        flux = np.array([phi(w[x]-w[adj[x]], p).sum()/len(adj[x]) if x not in B else 0 for x in range(n)])
        I = [x for x in range(n) if x not in B]
        if p >= 2:
            assert w.max() <= 2**(p-1)*(p-1)*E*D+1e-6 and (flux[I] >= 2**(2-p)-1e-5).all()
            b = rng.random(n); lam = 10**rng.uniform(-3, 0)
            h = solve(adj, B, p, 0., b); u = solve(adj, B, p, lam, b); v = u-h
            assert (v >= lam*0-1e-8).all() and v.max() <= 2**(p+1)*((p-1)*2**(p-2)+2)*n*E*lam
        else: assert (flux[I] <= 2**(2-p)+1e-5).all()
print("W bounds ok", round(time.time()-T0, 1))

# 3. trees with one boundary vertex: exact slope formula and monotonicity in p
for it in range(15):
    n = int(rng.integers(3, 10)); par = [0]+[int(rng.integers(i)) for i in range(1, n)]
    adj = [[] for _ in range(n)]
    for i in range(1, n): adj[i].append(par[i]); adj[par[i]].append(i)
    prev = None
    for p in (1.5, 2, 3, 6):
        acc = np.zeros(n); s = np.zeros(n); wt = np.zeros(n)
        for i in range(n-1, 0, -1): s[i] = 1+acc[i]**(1/(p-1)); acc[par[i]] += (s[i]+1)**(p-1)
        for i in range(1, n): wt[i] = wt[par[i]]+s[i]
        if wt.max() < 300: assert np.allclose(solve(adj, {0}, p, 1.), wt, rtol=1e-4)
        if prev is not None: assert (wt <= prev+1e-9).all()
        prev = wt
print("trees ok", round(time.time()-T0, 1))

# 4. radial graphs: W_{p2} <= C W_{p1}
def rad(e, p):
    th = 1/(p-1); s = 1.; W = 1.
    for j in range(len(e)-2, -1, -1): s = 1+(e[j+1]/e[j])**th*(s+1); W += s
    return W
worst = 0
for _ in range(4000):
    Ln = int(rng.integers(2, 60)); e = np.exp(np.cumsum(rng.normal(rng.normal(), rng.choice([.1, 1, 3]), Ln)).clip(-200, 200))
    for p1, p2 in ((1.5, 2), (2, 3), (2, 6), (3, 6)):
        t1, t2 = 1/(p1-1), 1/(p2-1)
        r = rad(e, p2)/rad(e, p1); worst = max(worst, r); assert r <= 1+2*math.exp(t1)*(1+1/(1-math.exp(-t2)))
print("radial ok, worst ratio", round(worst, 2), round(time.time()-T0, 1))

# 5. comb: counterexample to monotonicity in p (p1 = 2 < p2 = 4)
def comb(L):
    adj = [[] for _ in range(2*L)]                     # spine 0..L, leaves L+i, 1<=i<=L-1
    for i in range(L): adj[i].append(i+1); adj[i+1].append(i)
    for i in range(1, L): adj[i].append(L+i); adj[L+i].append(i)
    b = np.zeros(2*L); b[:L+1] = np.arange(L+1)/L; b[L+1:] = np.arange(1, L)/L
    return adj, b
def tau(L, p, runs):
    adj, h = comb(L); a = L**-2.; i = np.arange(1, L); res = []       # a = L^{-p2/(p2-2)}, p2 = 4
    f0 = h.copy(); f0[1:L] += a*4*i*(L-i)/L**2
    assert f0.min() >= 0 and f0.max() <= 1
    dfct = max(f0[x]-pmean(f0[adj[x]], p) for x in range(1, L))*L**2/a
    for _ in range(runs):
        f = f0.copy(); t = 0
        while np.abs(f[1:L]-h[1:L]).max() > a/4:
            x = int(rng.integers(1, L)); f[x] = pmean(f[adj[x]], p); t += 1
        res.append(t/(L-1))
    return np.mean(res), dfct
for L in (8, 16, 32):
    (t4, d4), (t2, _) = tau(L, 4, 3), tau(L, 2, 5)
    print(f"comb L={L}: rounds p=4 {t4:.1f} (/L^2 = {t4/L**2:.3f}), p=2 {t2:.1f}; defect*L^2/a at p=4: {d4:.2f}")
    assert t4 >= .03*L**2 and d4 < 20 and t2 <= 8*math.log(L)
    adj, _ = comb(L)
    hub = [list(a) for a in adj]+[[0, L]+list(range(L+1, 2*L))]      # hub joins boundary vertices only
    for y in hub[-1]: hub[y].append(2*L)
    assert diam(hub) <= 4 and sum(map(len, hub))//2 == 3*L
    for p in (2, 4): assert solve(adj, {0, L}|set(range(L+1, 2*L)), p, 1.).max() <= 1+2**(1/(p-1))+1e-6

# 6. random search for W_3/W_2 on small graphs (evidence only)
best = 0
for _ in range(60):
    adj = rgraph(int(rng.integers(4, 9)), rng.choice([.1, .3])); n = len(adj)
    B = set(rng.choice(n, int(rng.integers(1, n-1)), replace=False).tolist())
    best = max(best, solve(adj, B, 3, 1., tol=1e-8).max()/solve(adj, B, 2, 1., tol=1e-8).max())
print("largest W_3/W_2 found", round(best, 3)); assert best < 3

# 7. asynchronous runs against the upper bound of Theorem 1 and the lower bound
for p in (1.5, 2, 4):
    adj = rgraph(12, .1); B = {0}; I = list(range(1, 12)); W = solve(adj, B, p, 1.).max(); ts = []
    for _ in range(20):
        f = np.ones(12); f[0] = 0; t = 0
        while f.max() > .5: x = int(rng.integers(1, 12)); f[x] = pmean(f[adj[x]], p); t += 1
        ts.append(t)
    m = np.mean(ts); print(f"p={p}: W={W:.1f}, mean tau(1/2)/(|I| max(W,log|I|)) = {m/11/max(W, math.log(11)):.2f}")
    assert m <= 1.6*11*(math.log(22)+8*L_(p)*W*math.log(4)+2)
print("all ok", round(time.time()-T0, 1), "s")
