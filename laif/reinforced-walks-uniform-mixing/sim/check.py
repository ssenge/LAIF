"""Checks for PROOF.md. Support only, no part of a proof. Exit 0 only if every check passes.
1 exact (rational): structure lemma by full enumeration; 2 exact recursion for the law of S_n, decay in (1-a)n;
3 floating point: block lemma with random step laws; 4 exact group lemma, floating point bound on kappa_m."""
import itertools, math, sys
from collections import defaultdict
from fractions import Fraction as F
import numpy as np

def perms(d): return list(itertools.permutations(range(d)))
def mul(p, q): return tuple(p[i] for i in q)
def inv(p):
    r = [0]*len(p)
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
def gen(S, e):
    H, fr = {e}, [e]
    while fr:
        fr = [h for h in {mul(a, s) for a in fr for s in S} if h not in H]; H.update(fr)
    return H
def diam(S, e):
    H, fr, d = {e}, [e], 0
    while True:
        fr = [h for h in {mul(a, s) for a in fr for s in S} if h not in H]
        if not fr: return d
        H.update(fr); d += 1
def mixing(Gam, G):                       # irreducible and aperiodic: some power of the support is G
    A = set(Gam)
    for _ in range(len(G)**2):
        if len(A) == len(G): return True
        A = {mul(a, g) for a in A for g in Gam}
    return False
ok = True
def report(name, good, info=""):
    global ok; ok &= bool(good); print("PASS" if good else "FAIL", name, info)

e3 = (0, 1, 2); a, b = (1, 0, 2), (2, 0, 1)      # the pair of Remark 1.3 up to naming: a transposition and a 3-cycle

# 1. structure lemma: N=2, blocks {3,4},{5,6}; also non-uniform memory and inverted copies
def enumerate_walk(n, al, mu, q, inverted):
    """yield (probability, u, steps); u=0 for fresh"""
    def rec(m, p, u, X):
        if m > n: yield p, u, X; return
        for g, w in mu.items():
            yield from rec(m+1, p*w*(1 if m == 1 else 1-al), u+(0,), X+(g,))
        if m > 1:
            for j in range(1, m):
                x = X[j-1]; yield from rec(m+1, p*al*q(m, j), u+(j,), X+((inv(x) if inverted and m % 2 == 0 else x),))
    yield from rec(1, F(1), (), ())
mu = {a: F(1, 3), b: F(2, 3)}; al = F(3, 5); n, N = 6, 2; blocks = [(3, 4), (5, 6)]
unif = lambda m, j: F(1, m-1)
lin = lambda m, j: F(2*j, m*(m-1))
law_enum = defaultdict(F)
for q, inverted in ((unif, False), (lin, True)):
    joint = defaultdict(lambda: defaultdict(F)); tot = F(0); cnt_ok = True
    for p, u, X in enumerate_walk(n, al, mu, q, inverted):
        tot += p
        if not inverted:
            s = e3
            for x in X: s = mul(s, x)
            law_enum[s] += p
        rec = {m: u[m-1] for m in range(N+1, n+1) if u[m-1] > N}
        bad = set(rec) | set(rec.values())
        free = tuple(B for B in blocks if not bad & set(B))
        cnt_ok &= len(free) >= len(blocks) - 2*len(rec)
        ft = [m for B in free for m in B]
        key = (X[:N], tuple(rec.items()), free, tuple(X[m-1] for m in range(N+1, n+1) if m not in ft))
        joint[key][tuple(X[m-1] for m in ft)] += p
    good = tot == 1 and cnt_ok; seen = 0
    for (XN, rec, free, _), d in joint.items():
        ft = [m for B in free for m in B]; z = sum(d.values())
        def nu(m, g):
            old = {j: q(m, j) for j in range(1, N+1)}; Q = sum(old.values()); norm = 1-al+al*Q
            f = (lambda x: inv(x)) if inverted and m % 2 == 0 else (lambda x: x)
            return ((1-al)*mu.get(g, 0) + al*sum(w for j, w in old.items() if f(XN[j-1]) == g))/norm
        vals = set(mu) | {inv(x) for x in mu}
        for w in itertools.product(vals, repeat=len(ft)):
            pr = F(1)
            for m, g in zip(ft, w): pr *= nu(m, g)
            good &= d.get(w, 0) == z*pr
            seen += 1
        for m in ft: good &= all(nu(m, g) >= (1-al)*mu[g] for g in mu)
    report("structure lemma, exact, %s memory%s" % ("uniform" if q is unif else "linear", ", inverted copies" if inverted else ""), good, "%d identities" % seen)

# 2. exact law of S_n for two-element support: (S_n, number of steps equal to a) is a Markov chain
G3 = perms(3); ix = {g: i for i, g in enumerate(G3)}
Ra = [ix[mul(g, inv(a))] for g in G3]; Rb = [ix[mul(g, inv(b))] for g in G3]
def dp(al, wa, nmax, marks, frac=False):
    P = np.zeros((6, nmax+2), dtype=object if frac else float)
    if frac: P[:] = F(0)
    P[ix[a], 1] = wa; P[ix[b], 0] = 1-wa; out = {}
    k = np.array([F(i) for i in range(nmax+2)], dtype=object) if frac else np.arange(nmax+2.)
    if 1 in marks: out[1] = P.sum(1)
    for m in range(2, nmax+1):
        pa = (1-al)*wa + al*k[:m]/(m-1); cur = P[:, :m].copy()
        P[:, 1:m+1] = (cur*pa)[Ra]; P[:, 0] = 0*wa
        P[:, :m] += (cur*(1-pa))[Rb]
        if m in marks: out[m] = P[:, :m+1].sum(1)
    return out
d = dp(al, F(1, 3), 6, {6}, True)[6]
report("recursion = enumeration, n=6, exact", all(d[ix[g]] == law_enum[g] for g in G3))
Ks = (4, 8, 16, 24); rates = []; bound_ok = True
E6 = np.eye(6); Pa = np.array([[float(mul(x, a) == y) for y in G3] for x in G3]); Pb = np.array([[float(mul(x, b) == y) for y in G3] for x in G3])
U6 = np.ones((6, 6))/6; T = (Pa+Pb)/2
def kap(T, m, U): return 1-np.linalg.norm(np.linalg.matrix_power(T, m)-U, 2)**2
def eta(k, m, al): return max(k/(2+al*m*(m-1)), k*k/(16*(1+al*m)))
k2 = kap(T, 2, U6)
for A in (0., .3, .5, .7, .9, .99, .997):
    ns = [round(K/(1-A)) for K in Ks]; r = dp(A, .5, max(ns), set(ns))
    dinf = [6*abs(r[m]-1/6).max() for m in ns]
    rates.append(math.log(dinf[1]/dinf[3])/(Ks[3]-Ks[1]))
    bound_ok &= all(x <= 12*math.exp(-(1-A)*eta(k2, 2, A)*m/(2048*(1+2*A))) for x, m in zip(dinf, ns))
    print("   alpha=%.3f  d_inf at (1-alpha)n=%s: %s" % (A, Ks, " ".join("%.2e" % x for x in dinf)), " rate %.3f" % rates[-1])
report("S_3 pair outside Theorem 1.6: kappa_1=0<kappa_2, decay rate in (1-alpha)n bounded below", min(rates) > .15 and abs(kap(T, 1, U6)) < 1e-12 < k2 and bound_ok, "min rate %.3f, kappa_2 %.3f" % (min(rates), k2))

# 3. block lemma
rng = np.random.default_rng(1)
def reg(G): 
    I = {g: i for i, g in enumerate(G)}
    R = {}
    for g in G:
        M = np.zeros((len(G),)*2); M[range(len(G)), [I[mul(x, g)] for x in G]] = 1; R[g] = M
    return R
worst = 9.; cases = 0
cyc = [tuple((i+s) % 7 for i in range(7)) for s in range(7)]
for G, supports in ((G3, [(a, b)]), (perms(4), [((1, 2, 3, 0), (1, 2, 0, 3)), ((1, 0, 2, 3), (1, 2, 3, 0), (0, 2, 3, 1))]), (cyc, [(cyc[0], cyc[1]), (cyc[1], cyc[2])])):
    R = reg(G); U = np.ones((len(G),)*2)/len(G)
    for S in supports:
        assert mixing(S, G)
        for al_ in (0., .1, .5, .9, .99):
            for m in (1, 2, 3, 5, 9, 20):
                for mode in range(4):
                    w = rng.dirichlet(np.ones(len(S))); TT = sum(x*R[g] for x, g in zip(w, S)); km = max(0, kap(TT, m, U))
                    D = np.eye(len(G)); one = S[rng.integers(len(S))]
                    for _ in range(m):
                        c = al_*(1 if mode < 2 else rng.random()); h = one if mode % 2 == 0 else G[rng.integers(len(G))]
                        D = D @ ((1-c)*TT + c*R[h])
                    de = 1-np.linalg.norm(D-U, 2)**2; lo = (1-al_)*eta(km, m, al_); cases += 1
                    if lo > 1e-9: worst = min(worst, de/lo)
                    if de < lo-1e-9: worst = -1
report("block lemma: 1-|A|^2 >= (1-alpha) eta_m", worst >= 1, "%d cases, smallest ratio %.2f" % (cases, worst))

# 4. H_m = <Gamma^-m Gamma^m>, D_m, kappa_m
def chain(S, G, e):
    A, m, sizes = {e}, 0, []
    while True:
        A = {mul(x, g) for x in A for g in S}; m += 1
        B = {mul(inv(x), y) for x in A for y in A}; H = gen(B, e); sizes.append(len(H))
        if len(H) == len(G): return m, sizes, diam(B, e)
        if m > 1 and sizes[-1] == sizes[-2]: return None, sizes, None
bad = tot = uncov = 0; maxm = 0; worstk = 9.
for d_, r in ((3, 2), (3, 3), (4, 2), (4, 3)):
    G = perms(d_); e = tuple(range(d_)); R = reg(G); U = np.ones((len(G),)*2)/len(G)
    for t, S in enumerate(itertools.combinations(G, r)):
        mix = mixing(S, G); m, sizes, D = chain(S, G, e)
        bad += mix != (m is not None)            # equivalence: irreducible+aperiodic iff the chain reaches G
        if not mix: continue
        tot += 1; uncov += m > 1; maxm = max(maxm, m); bad += m > math.log2(len(G)) or any(s < min(2**(i+1), len(G)) for i, s in enumerate(sizes))
        if t % 7 == 0:
            k = kap(sum(R[g] for g in S)/r, m, U); worstk = min(worstk, k*2*m*D*D*r)
report("group lemma, exhaustive in S_3 and S_4", bad == 0, "%d supports, %d outside Theorem 1.6, largest m0 %d" % (tot, uncov, maxm))
report("kappa_m0 >= mu_*/(2 m0 D^2)", worstk >= 1-1e-9, "smallest ratio %.2f" % worstk)
report("constants", (4*math.log(4)-3)/16 > 1/7 and 1/12+math.sqrt(1/12) < 3/8 and 2*math.exp(-1/32) > 1)
sys.exit(0 if ok else 1)
