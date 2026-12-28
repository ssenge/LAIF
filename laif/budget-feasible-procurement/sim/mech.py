"""The mechanism of Theorem 1 (PROOF.md), exact rational arithmetic, with an adversarial test of ratio, monotonicity and payments."""
import itertools, random, sys, time, os
from fractions import Fraction as F
from multiprocessing import Pool
TH, ETA = F(9, 100), F(1, 50); E1 = (2*TH+ETA)/(1+2*TH); H = F(1, 2)
f = lambda x: x if x <= H else max(x, x/2+F(1, 4)+TH)
def cap(u):                                   # sup{x : f(x) <= u}
    if u <= H: return u
    A = u-H
    return H if A <= TH else H+min(A, 2*(A-TH))
def run(v, c):
    """returns (winners {i: offer cut at the cap}, name of the case)"""
    N = [i for i in range(len(v)) if c[i] <= 1]
    if not N: return {}, 'none'
    N.sort(key=lambda i: (0, 0, i) if c[i] == 0 else (1, F(f(c[i]))/v[i], i))
    d = [None if c[i] == 0 else v[i]/f(c[i]) for i in N]      # None = infinite
    K, s, mx, tau = 0, F(0), F(0), F(0)
    for k, i in enumerate(N):
        s2, m2 = s+v[i], max(mx, v[i])
        if d[k] is None or s2-m2 <= d[k]: K, s, mx, tau = k+1, s2, m2, s2-m2
        else: break
    S = sorted(N[:K])
    if K == 1: return {S[0]: min(F(1), cap(v[S[0]]/d[1])) if len(N) > 1 and d[1] else F(1)}, '0'
    r = max(tau, d[K] if K < len(N) else F(0))
    u = {i: v[i]/s for i in S}; r = r/s; e = 1-r                # scaled to v(S) = 1
    pay = {}
    def offer(i, P):
        P = min(P, cap(u[i]/r), 1); ok = c[i] <= P
        if ok: assert i not in pay; pay[i] = P
        return ok
    allcap = lambda X: [offer(i, F(1)) for i in X]
    a = max(S, key=lambda i: (u[i], -i)); p = u[a]; T = [i for i in S if i != a]; q = 1-p
    if e >= E1:
        R = 2+r*(1+2*TH); b = (R*p-1-r*TH)/r
        if b > 1: assert offer(a, F(1)) or c[a] > cap(u[a]/r)
        elif b < 0: allcap(T)
        elif offer(a, b):
            for i in T: offer(i, (1-b)*u[i]/q)
        else: allcap(T)
        return pay, '1'
    for j in S:
        if e <= u[j] <= H-TH:
            allcap([i for i in S if i != j]); offer(j, 1-(1-u[j])/r); return pay, '2'
    Z = [i for i in S if u[i] < e]; z = sum((u[i] for i in Z), F(0)); L = [i for i in S if i not in Z]
    if z >= e:
        g, G = F(0), set()
        for i in Z:
            if g < e: g += u[i]; G.add(i)
        allcap([i for i in S if i not in G]); return pay, '3'
    if len(L) == 1: offer(a, F(1)); return pay, '4'
    assert len(L) == 2; b = [i for i in L if i != a][0]; A = u[a]/r-H
    if A <= TH: allcap([a, b]); return pay, '5a'
    w = min(A, 2*(A-TH)); e_ = e/r; X = (u[a]+z)/r
    if min(3*A-e_-w-TH, 2*A-TH) >= ETA*X:
        allcap([a])
        if not offer(b, H-w): allcap(Z)
        return pay, 'K1'
    if offer(a, H):
        if not offer(b, H): allcap(Z)
    else: allcap([b]+Z)
    return pay, 'K2'

def opt(v, c):
    I = [i for i in range(len(v)) if c[i] <= 1]; best = F(0)
    for m in range(1 << len(I)):
        C = V = F(0)
        for k, i in enumerate(I):
            if m >> k & 1: C += c[i]; V += v[i]
        if C <= 1 and V > best: best = V
    return best
def check(v, c, R):
    W, name = run(v, c); assert sum(W.values()) <= 1, (v, c, name, W)
    if min(c) > 1: return F(1), name
    for i, P in W.items():
        assert c[i] <= P
        for x in (c[i]*F(R.randint(0, 99), 100), P+F(1, R.choice([10**6, 1000, 50, 5])), F(R.randint(0, 100), 100)):
            w = i in run(v, c[:i]+[x]+c[i+1:])[0]
            assert (w or x > c[i]) and not (w and x > P), ('monotone/threshold', v, c, i, x, P, name)
    return opt(v, c)/sum(v[i] for i in W), name
def seed(R):
    n = R.randint(2, 8); D = 1000; k = R.randint(0, 3)
    v = [F(R.randint(850, 1150), D) if i < k else F(R.choice([R.randint(1, 1200), R.randint(1, 200)]), D) for i in range(n)]
    c = [R.choice([F(0), F(500+R.randint(-90, 120), D), F(R.randint(0, 1000), D), min(F(1), x/2*F(R.randint(80, 130), 100))]) for x in v]
    return v, c
def climb(a):
    s, sec = a; R = random.Random(s); t = time.time(); top = {}; cnt = 0
    while time.time()-t < sec:
        v, c = seed(R); b, nm = check(v, c, R); fails = 0
        while fails < 150:
            w, x = v[:], c[:]; i = R.randrange(len(v)); st = F(R.choice([1, 3, 10, 40, 150]), 1000)*R.choice([-1, 1])
            if R.random() < .5: w[i] = max(F(1, 1000), w[i]+st)
            else: x[i] = min(F(1), max(F(0), x[i]+st))
            if R.random() < .3: j = R.randrange(len(v)); x[j] = min(F(1), max(F(0), x[j]-st))
            g, nm2 = check(w, x, R); cnt += 1
            if g >= b: fails = 0 if g > b else fails+1; v, c, b, nm = w, x, g, nm2
            else: fails += 1
        if b > top.get(nm, (0,))[0]: top[nm] = (b, v, c)
    return cnt, top
if __name__ == '__main__':
    sec = float(sys.argv[1]); p = os.cpu_count(); T = {}; tot = 0
    with Pool(p) as pool:
        for cnt, top in pool.imap_unordered(climb, [(s, sec) for s in range(p)]):
            tot += cnt
            for k, x in top.items():
                if x[0] > T.get(k, (0,))[0]: T[k] = x
    print('instances', tot)
    for k, (b, v, c) in sorted(T.items()): print(k, float(b), [float(x) for x in v], [float(x) for x in c])
    assert max(x[0] for x in T.values()) <= 3-ETA; print('ALL OK')
