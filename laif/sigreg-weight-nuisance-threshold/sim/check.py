"""Checks for the SIGReg weight thresholds."""
import itertools
import numpy as np
t = 3*np.arange(17)/16; g = np.exp(-t*t/2); w = 3/16*g*np.r_[1, np.full(15, 2), 1]
C, W, W2 = (w*t*t).sum(), w[1:].sum(), (w*g*g)[1:].sum(); print("C", C.round(5), "ratio", ((w*t*t*g).sum()/C).round(4))
assert (w*t*t*g).sum()/C < (w*g)[1:].sum()/W

def bound(G, V):
    b = (G-2+V/G)/(G*(V-1)); return min(b, 1/(V-1), 1/G)/C if V > G else b/C
for G, V in ((2, 2), (2, 4), (2, 8), (2, 10)):
    b = bound(G, V); print("views", G, "+", V-G, "safe weight, rounded down", np.floor(b*1e4)/1e4, "with 1 - lambda", np.floor(b/(1+b)*1e4)/1e4)

# nodes of Algorithm 1 in [1]: 17 equidistant nodes in [-5, 5], trapezoidal rule
u = np.linspace(-5, 5, 17); C1 = (5/8*np.r_[.5, np.ones(15), .5]*np.exp(-u*u/2)*u*u).sum()
print("Algorithm 1 of [1]: C %.4f, 2 + 6 views, safe weight, rounded down" % C1, np.floor(1/(7*C1)*1e4)/1e4)
assert round(C1, 4) == 2.5066 and 1/(7*C1) > .0569

# Theorem 4
c = np.linspace(0, 1, 20001)
def gain(lam, G, V):
    L = V-G; e = lambda a: 1-np.exp(-np.outer(a, t*t))
    return (L/V*(lam*(((L-1)*e(2*c-c*c)+2*G*e(c))@w)-2*c)).max()
def certified(lam, G, V, N, n): M = N*V; return gain(lam, G, V) > lam*((M-V)*W/(n-1)+V*V*W2/(M-V))
for N, n, lam in ((256, 29000, .081), (256, 1.28e6, .068), (4096, 1e8, .062)):
    first = next(l for l in np.arange(.055, .2, .0001) if certified(l, 2, 8, N, n))
    assert certified(lam, 2, 8, N, n) and first <= lam; print("Theorem 4: N", N, "n", int(n), "first weight", first.round(4))
assert certified(.1, 2, 8, 256, 29000)
b = bound(2, 8); assert gain(.999*b, 2, 8) == 0 < gain(1.01*b, 2, 8)

# one scene repeated 256 times, weight 0.02, 2 + 6 views: invariant encoders against independent normal embeddings
invariant, noisy = .02*2048*(w*(1-g)**2).sum(), 1.25+.02*(w*(1-g*g)).sum()
assert round(invariant, 2) == 16.47 and round(noisy, 2) == 1.27; print("repeated scene: at least %.2f against %.2f" % (invariant, noisy))

# Theorem 2 by enumeration: d = 1, n scenes all in the batch, K nuisance values, tables hg, hl
def loss(hg, hl, G, V, lam):
    n, K = hg.shape; L = V-G; M = n*V
    vg, vl, D = hg.var(1).mean(), hl.var(1).mean(), ((hg.mean(1)-hl.mean(1))**2).mean()
    inv = ((G-2+V/G)*vg+L*(vl+D))/V
    pg, pl = (np.exp(1j*t[:, None, None]*h).mean(2) for h in (hg, hl)); mix = G*pg+L*pl
    same = (G*(G-1)*abs(pg)**2+L*(L-1)*abs(pl)**2+2*G*L*(pg*pl.conj()).real).sum(1)
    cross = abs(mix.sum(1))**2-(abs(mix)**2).sum(1)
    return inv+lam*(w*(1+(same+cross)/M-2*g*mix.sum(1).real+M*g*g)).sum()
rng = np.random.default_rng(0); worst = -np.inf
for trial in range(400):
    G, V = [(1, 2), (1, 4), (2, 4), (2, 6), (2, 8), (3, 4)][trial % 6]; n, K = 2+trial % 2, 2
    hg, hl = rng.normal(size=(2, n, K))*rng.choice([.05, .3, 1, 3]); lam = bound(G, V)
    tot = 0                                          # mean loss of the invariant encoders over all frozen draws
    for x in itertools.product(range(2*K), repeat=n):
        val = np.array([[*hg[i], *hl[i]][x[i]] for i in range(n)]); p = np.prod([(G if k < K else V-G)/(V*K) for k in x])
        tot += p*loss(np.repeat(val[:, None], K, 1), np.repeat(val[:, None], K, 1), G, V, lam)
    diff = tot-loss(hg, hl, G, V, lam); worst = max(worst, diff); assert diff < 0
print("Theorem 2: 400 random encoders, frozen draws at the threshold always better, largest difference %.1e" % worst)

# expected loss of the noisy encoder of Theorem 4 against a simulation of the loss in the code
d, N, G, V, lam, x = 16, 64, 2, 8, .1, .12; L, M = V-G, N*V; u = 2*x-x*x; vals = []
for _ in range(1500):
    a = rng.normal(size=(1, N, d)); h = np.concatenate([np.repeat(a, G, 0), (1-x)*a+np.sqrt(u)*rng.normal(size=(L, N, d))])
    A = rng.normal(size=(d, 32)); A /= np.linalg.norm(A, axis=0); z = np.exp(1j*t[:, None, None]*(h.reshape(-1, d)@A)).mean(1)
    vals.append(((h-h[:G].mean(0))**2).mean()+lam*M*(w[:, None]*abs(z-g[:, None])**2).sum(0).mean())
same = G*(G-1)+L*(L-1)*np.exp(-t*t*u)+2*G*L*np.exp(-t*t*x)
exact = 2*L*x/V+lam*(w*(1+same/V+(M-V)*g*g-2*M*g*g+M*g*g)).sum(); se = np.std(vals)/1500**.5
print("expected loss %.4f, simulated %.4f +- %.4f" % (exact, np.mean(vals), se)); assert abs(exact-np.mean(vals)) < 4*se
