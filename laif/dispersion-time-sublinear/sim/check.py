"""Checks for proofs/PROOFS.md.  python check.py  (one core, under 2 minutes)"""
import math, itertools, random, sys, time
import numpy as np
from numba import njit
rng = random.Random(1)

def rand_graph(n, p):
    a = np.zeros((n, n))
    for i in range(1, n):
        j = rng.randrange(i); a[i, j] = a[j, i] = 1
    for i, j in itertools.combinations(range(n), 2):
        if rng.random() < p: a[i, j] = a[j, i] = 1
    return a

def trap_graph(n, b, g):            # hub 0, leaves 1..n, two cliques; first g vertices of each are ports
    N = 1 + n + 2*b; a = np.zeros((N, N)); a[0, 1:n+1] = a[1:n+1, 0] = 1
    for s in (n+1, n+1+b):
        a[s:s+b, s:s+b] = 1 - np.eye(b); a[0, s:s+g] = a[s:s+g, 0] = 1
    return a

def hit(a, v):
    n = len(a); P = a / a.sum(1)[:, None]; k = [i for i in range(n) if i != v]
    h = np.zeros(n); h[k] = np.linalg.solve(np.eye(n-1) - P[np.ix_(k, k)], np.ones(n-1)); return h

def harm(a, o, A):                  # e_A, kappa_A, h_A, expected T_A from o
    n = len(a); d = a.sum(1); P = a / d[:, None]; A = sorted(A); F = [i for i in range(n) if i not in A]
    G = np.linalg.inv(np.eye(len(F)) - P[np.ix_(F, F)]); i = F.index(o)
    e = np.zeros(n); e[A] = G[i] @ P[np.ix_(F, A)]
    h = np.zeros(n); h[F] = G[:, i] / G[i, i]
    return e, G[i, i] / d[o], h, G[i].sum()

# 1. identities and the key inequality of Theorem 2, along simulated settlements
for _ in range(150):
    n = rng.randrange(4, 12); a = rand_graph(n, rng.random()*.7); d = a.sum(1); m = d.sum()/2
    H = np.array([hit(a, v) for v in range(n)]).T          # H[x,v]
    o = next(o for o in range(n) if all(H[o, v] >= H[v, o] - 1e-7 for v in range(n)))
    assert all(H[o, v] >= m/d[v] - 1e-7 for v in range(n) if v != o)
    A = set(range(n)) - {o}; old = []; kap = 0
    while A:
        e, k, h, _t = harm(a, o, A)
        assert abs(e.sum() - 1) < 1e-8 and k >= kap - 1e-9; kap = k
        for v in A:
            assert abs(e[v] - k*(a[v] @ h)) < 1e-8
            assert e[v] >= sum(ey/d[y] for y, ey in old if a[v, y]) - 1e-9
        y = rng.choices(range(n), [max(x, 0) for x in e])[0]; old.append((y, e[y])); A.remove(y)
print("1 ok: harmonic measure identities, key inequality, choice of origin")

def exact(a, o):                    # exact law of last vertex; exact lower bound E H(o,V) <= E tau
    n = len(a); cur = {frozenset(range(n)) - {o}: 1.0}
    for _ in range(n-2):
        nxt = {}
        for A, p in cur.items():
            e = harm(a, o, A)[0]
            for y in A: nxt[A-{y}] = nxt.get(A-{y}, 0) + p*e[y]
        cur = nxt
    return {next(iter(A)): p for A, p in cur.items()}

# 2. Theorem 2 numerics: constants
for n in [2, 3, 5, 10, 100, 10**4, 10**8]:
    for m in {n-1, 2*n, n*(n-1)//2}:
        L = 1 + math.log(n); D = 46*math.sqrt(m)*L
        assert D >= 24 and (D/4-3)*(D/(4*m))/(12*math.e*L) >= 2*L
        assert n*(math.exp(-2*L) + 2**(-D/8)) < .5
worst = 9
for _ in range(25):
    n = rng.randrange(4, 9); a = rand_graph(n, rng.random()*.6)
    r = max(sum(p*hit(a, v)[o] for v, p in exact(a, o).items()) for o in range(n))/n; worst = min(worst, r)
print("2 ok: constants; smallest max_o E H(o,last)/n on small random graphs: %.3f" % worst)

# 3. hitting time bound H(x,v) <= 8m/g for v in the cliques
for n, b, g in [(60, 8, 1), (200, 14, 3), (300, 17, 5)]:
    a = trap_graph(n, b, g); m = a.sum()/2; assert m == n + 2*g + b*(b-1)
    mx = max(hit(a, v).max() for v in (n+1, n+b, n+1+b, n+2*b)); assert mx <= 8*m/g
print("3 ok: hitting times of the cliques")

# 4. simulation of the process on the trap graph, grouped by symmetry
@njit
def sim(n, b, g, start, seed):
    """start 0 hub, 1 leaf, 2 clique 1.  Returns tau, class of last vertex (0 hub,1 leaf,2,3 cliques), filled in Q2 when leaves full"""
    np.random.seed(seed); k = n; hub = True
    vac = np.ones((2, b), np.bool_); cnt = np.array([b, b]); tau = 0; last = -1; q2 = -1
    for i in range(1 + n + 2*b):
        t = 0; pos = -1; c = 0; where = 0
        if start == 0: where = 0
        elif start == 1: where = 1
        else: where = 2; c = 0; pos = b-1
        if start == 1:
            if i == 0: k -= 1; last = 1; continue
            t = 1; where = 0
        while True:
            if where == 0:
                if hub: hub = False; last = 0; break
                # skip visits to occupied leaves in one draw
                stop = (k + 2*g) / (n + 2*g)
                if stop < 1: t += 2*int(math.log(1-np.random.random())/math.log(1-stop))
                t += 1; r = np.random.random()*(k + 2*g)
                if r < k:
                    k -= 1; last = 1
                    if k == 0: q2 = b - cnt[1]
                    break
                r -= k; c = 0 if r < g else 1; pos = int(r - c*g); pos = min(pos, g-1); where = 2
            else:
                if vac[c, pos]: vac[c, pos] = False; cnt[c] -= 1; last = 2 + c; break
                if cnt[c] == 0:          # full clique: draw the whole stay (port visits, interior stays, interior steps)
                    s = 0 if pos < g else np.random.geometric(g/(b-1))
                    M = np.random.geometric(1/b); J = np.random.binomial(M-1, (b-g)/(b-1))
                    t += s + M + J + (np.random.negative_binomial(J, g/(b-1)) if J else 0); where = 0; continue
                t += 1
                if pos < g:
                    r = np.random.randint(b)
                    if r == b-1: where = 0; continue
                else: r = np.random.randint(b-1)
                pos = r if r < pos else r+1
        if t > tau: tau = t
    return tau, last, q2

def direct(a, o):                   # plain step-by-step simulation
    n = len(a); nb = [list(np.nonzero(a[i])[0]) for i in range(n)]; occ = set(); tau = 0
    for _ in range(n):
        x = o; t = 0
        while x in occ: x = rng.choice(nb[x]); t += 1
        occ.add(x); tau = max(tau, t)
    return tau
n, b, g = 30, 6, 2; a = trap_graph(n, b, g)
for st, o in ((0, 0), (1, 1), (2, n+b)):
    x = np.array([direct(a, o) for _ in range(3000)]); y = np.array([sim(n, b, g, st, s)[0] for s in range(20000)])
    z = (x.mean()-y.mean())/math.sqrt(x.var()/len(x)+y.var()/len(y)); print("   direct %.1f grouped %.1f z=%.2f" % (x.mean(), y.mean(), z)); assert abs(z) < 4
print("4 ok: grouped simulation agrees with direct simulation")
ratios = []
for n in [10**4, 10**5, 10**6, 10**7]:
    b = int(math.sqrt(n)); g = max(1, int(b/(1.5*math.log(n)))); N = 1+n+2*b; R = 20 if n < 10**7 else 5; w = 0
    t0 = time.time()
    for st in (0, 1, 2):
        v = [sim(n, b, g, st, 100+s) for s in range(R)]; w = max(w, np.mean([q[0] for q in v]))
        print("   n=%d b=%d g=%d start %d: mean tau/N=%.3f  last in clique %d/%d" % (n, b, g, st, np.mean([q[0] for q in v])/N, sum(q[1] >= 2 for q in v), R))
    ratios.append(w/N); print("   worst start %.3f  tau/(sqrt n ln^2 n)=%.2f  %.0fs" % (w/N, w/math.sqrt(n)/math.log(n)**2, time.time()-t0), flush=True)
assert all(x > y for x, y in zip(ratios, ratios[1:])) and ratios[-1] < .5
print("5 ok: ratio tau/N falls:", [round(float(r), 3) for r in ratios])
