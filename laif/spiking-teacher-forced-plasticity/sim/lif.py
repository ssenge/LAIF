"""LIF neuron (Euler, exponential synaptic current, hard reset, refractory) + clamped pair STDP on T_K."""
import numpy as np
from itertools import permutations, product
from math import comb, exp
dt, L, tm, ts, tref = .1, 60., 20., 5., 3.
def lif(X, W, th, jump=False):
    """X: trials x n bits (spike at 0), W: runs x n. Returns spike counts and first spike time, runs x trials."""
    d = W @ X.T; V = np.zeros_like(d); I = d.copy(); ref = np.zeros_like(d); ns = np.zeros(d.shape, int); first = np.full(d.shape, np.nan)
    if jump: V, I = d.copy(), 0*d
    for k in range(int(L/dt)):
        f = (V >= th) & (ref <= 0); first[f & (ns == 0)] = k*dt; ns += f; V[f] = 0; ref[f] = tref
        a = ref > 0; V = np.where(a, 0, V+dt*(-V+I)/tm); I = I*(1-dt/ts); ref = ref-dt
    return ns, first
def task(K):
    n = 2*K+2; e = lambda *s: [int(i in s) for i in range(n)]; a = lambda k: 2+k; b = lambda k: 2+K+k
    return np.array([e(0,1,b(k)) for k in range(K)]+[e(0,a(k)) for k in range(K)]), np.array([e(0,b(k)) for k in range(K)]+[e(a(k)) for k in range(K)])
def train(seq, t0, w0, p, ep):
    """pair STDP, all-to-all traces that persist between trials; p = Ap, Am, tp, tn, gap, mu (weight dependence), wmax"""
    Ap, Am, tp, tn, gap, mu, wm = p; w = w0.copy(); r = np.zeros(len(w)); o = 0.
    for _ in range(ep):
        for x, y in seq:
            on = x > 0
            def pre():
                nonlocal w, r; w = np.where(on, np.maximum(0, w-Am*(w/wm)**mu*o), w); r = r+on
            def post():
                nonlocal w, o; w = np.minimum(wm, w+Ap*(1-w/wm)**mu*r); o += 1
            pre(); el = 0.
            if y:
                r = r*exp(-t0/tp); o *= exp(-t0/tn); el = t0; post()
            r = r*exp(-(gap-el)/tp); o *= exp(-(gap-el)/tn)
    return w
rng = np.random.default_rng(1)
P, N = task(1); X = np.vstack([P, N])
pk = lif(np.array([[1.]]), np.array([[1.]]), 9)  # silent run, then the PSP peak by a threshold scan
g = np.linspace(.01, .5, 2000); ns = np.array([lif(np.array([[1.]]), np.array([[1.]]), t)[0][0,0] for t in g[::20]]); peak = g[::20][ns > 0].max()
s = 1/peak; w = np.array([[1,1,2,1.]])*s; ns, f = lif(X, w, 2.5); print("Thm 6(i) current synapses: counts", ns[0], "first", f[0]); assert (ns[0] == [1,1,0,0]).all() and f[0,0] == f[0,1] > 0
t0 = f[0,0]
ns, fj = lif(X, np.array([[1,1,2,1.]]), 2.5, True); print("Thm 6(i) jumps: counts", ns[0], "first", fj[0]); assert (ns[0] == [1,1,0,0]).all() and fj[0,0] == 0
def orders(K, P, N, lab): 
    for a in permutations(range(2*K)):
        for b in permutations(range(2*K)):
            i, j = iter(a), iter(b); yield [(P[next(i)], 1) if y else (N[next(j)], 0) for y in lab]
best = 0; both = 0; hits = 0; runs = 0
for trial in range(250):
    p = (rng.uniform(0,2), rng.uniform(0,2), rng.uniform(5,60), rng.uniform(5,120), rng.uniform(61,200), rng.choice([0,.5,1]), rng.uniform(1,6)*s/2)
    lab = rng.permutation([1,1,0,0]); jump = rng.random() < .3; w0 = np.full(4, rng.uniform(0, p[-1])); w0[:2] = rng.uniform(0, p[-1], 2); ep = rng.integers(1, 6)
    if jump: p = p[:6]+(p[6]/s*2,); w0 = w0/s
    W = np.array([train(q, 0. if jump else t0, w0, p, ep) for q in orders(1, P, N, lab)])
    # orders are (id,id),(id,swap),(swap,id),(swap,swap): run k and 3-k exchange synapses a and b exactly (alpha, beta may change)
    assert all(W[k,2] == W[3-k,3] and W[k,3] == W[3-k,2] for k in range(4))
    dr = W @ X.T * (1 if jump else peak); cand = np.unique(np.round(np.sort(dr.ravel()), 9)); 
    for th in (cand[1:]+cand[:-1])/2:     # every relevant threshold
        if th <= 1e-6: continue
        nsp, _ = lif(X, W, th, jump); ok = ((nsp > 0) == [1,1,0,0]).all(1); runs += 4
        assert not any(ok[k] and ok[3-k] for k in range(2)); best = max(best, ok.mean()); hits += ok.sum()
print(f"K=1: {runs} trained/tested runs, max success fraction over orders {best}, successes {hits}"); assert 0 < best <= .5
# positive control: a task with a count-based solution is learned by the same rule in every order
Pc, Nc = np.array([[1,1,0],[1,1,0]]), np.array([[1,0,1],[0,0,1]]); W = np.array([train(q, t0, np.zeros(3), (1,0,20,20,100,0,s), 3) for q in orders(1, Pc, Nc, [1,0,1,0])])
nsp, _ = lif(np.vstack([Pc, Nc]), W, 1.5); assert ((nsp > 0) == [1,1,0,0]).all(); print("control task learned in all orders")
# K=2: clamped rule of Theorem 2 as an eligibility rule and random STDP, all 576 orders
P2, N2 = task(2); X2 = np.vstack([P2, N2]); lab = [1]*4+[0]*4; O = list(orders(2, P2, N2, lab)); mx = 0
for trial in range(12):
    p = (rng.uniform(.2,2), rng.uniform(0,2), rng.uniform(20,400), rng.uniform(20,400), 70, rng.choice([0,1]), 2*s); w0 = np.array([s,s]+[s]*4)
    W = np.array([train(q, t0, w0, p, 1) for q in O]); W[:, :2] = s*rng.uniform(.5, 1.5, 2)
    for th in np.linspace(.5, 5, 19): mx = max(mx, ((lif(X2, W, th)[0] > 0) == [1]*4+[0]*4).all(1).mean())
print("K=2 STDP: max success", mx, "bound", 1/comb(4,2)); assert mx <= 1/6+1e-12
def g(j, q):
    pos = [t for t, (x, y) in enumerate([e for e in q if e[1]]) if x[j]]; return s*(2 if len(pos) == 1 and pos[0] < 2 else 1)
W = np.array([[g(j, q) for j in range(6)] for q in O]); m = ((lif(X2, W, 2.5)[0] > 0) == [1]*4+[0]*4).all(1).mean(); print("K=2 optimal rule:", m); assert abs(m-1/6) < 1e-12
# Corollary 8: a bistable rule, drift w(w-.5)(1-w) per pre-post pair, stable at 0 and 1; (1,1,1,0) solves T_1 and is stable
cub = lambda w, q, ep: [w := np.clip(w+(x*y)*w*(w-.5)*(1-w), 0, 1) for _ in range(ep) for x, y in q][-1]
ws = np.array([1,1,1,0.]); assert ((lif(X, ws[None]*s, 1.5)[0][0] > 0) == [1,1,0,0]).all()
for q in orders(1, P, N, [1,1,0,0]):
    assert (cub(ws, q, 1) == ws).all() and abs(cub(ws+[-.1,-.1,-.1,.1], q, 400)-ws).max() < 1e-6
    for v in (.3, .5, .8): we = cub(np.array([1,1,v,v]), q, 400); assert not ((lif(X, we[None]*s, 1.5)[0][0] > 0) == [1,1,0,0]).all()
print("Cor 8: bistable rule has an attracting solution (1,1,1,0) of T_1 and fails from equal a, b")
# Section 6: additive STDP, t0>0, separated trials: all weights go to wmax; at t0=0 with (2.2) convention all go to 0
we = train([(x,1) for x in P]+[(x,0) for x in N], t0, np.full(4,.1), (1,1,20,20,1e4,0,s), 50); assert (we == s).all(); print("additive STDP -> all wmax")
# Section 6 formula against hard reset with overshoot: weights 3 at t=0 and .9 at t=1, th=1, tau=20
print("after a jump to 3: hard reset V(1) =", .9, "; formula with eta=-th*exp: V(1) =", round((3-1)*exp(-1/20)+.9, 3), "(fires again)")
# upward-crossing convention, box kernel, spikes of channels 1,2,3 at 0,1,2
cr = lambda v: [t for t in range(3) if v[t] >= 1 and (t == 0 or v[t-1] < 1)]
u, v = np.array([1,1,2.]), np.array([1,-5,.5]); print("upward crossing: spikes", cr(u), cr(v), "average", cr((u+v)/2)); assert cr(u) == cr(v) == [0] != cr((u+v)/2)
print("ALL OK")
