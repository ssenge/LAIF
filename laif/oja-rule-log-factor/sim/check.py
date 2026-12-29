"""Checks for PROOFS.md: lemmas on random states, every numeric constant, simulation of the full rule."""
import math, time
import numpy as np
rng = np.random.default_rng(1); t00 = time.time()
ln, ex, sq = math.log, math.exp, math.sqrt

def step(w, x, eta):
    y = np.sum(w*x, 1, keepdims=True)
    return w + eta*y*(x - y*w)

# --- Lemma 1 (norm), Lemma 2 (drift, second moment), exact expectation over finite random D
for _ in range(3000):
    n = rng.integers(2, 6); N = 12
    X = rng.normal(size=(N, n))*rng.uniform(.05, 2, n); X /= np.linalg.norm(X, axis=1)[:, None]
    lam, U = np.linalg.eigh(X.T@X/N); X = X@U[:, ::-1]; lam = lam[::-1]; gap = lam[0]-lam[1]
    eta = rng.uniform(1e-3, .4); w = rng.normal(size=n); w *= sq(1+rng.uniform(0, .2))/np.linalg.norm(w)
    d = w@w-1; W = step(np.repeat(w[None], N, 0), X, eta); u1 = (W**2).sum(1)
    assert u1.min() >= 1-1e-12 and u1.max()-1 <= max(d, eta/2)+1e-12
    e = w[1:]@w[1:]; a2 = w[0]**2; y = X@w; r = X-y[:, None]*w
    assert (r**2).sum(1).max() <= 1+1e-12
    g = y*(r[:, 1:]@w[1:]); assert g.mean() <= -gap*a2*e+1e-12
    # MGF bound used in Lemma 3
    al = min(.5, 2*a2, 2*(1-e)) if e < 1 else 0
    if al > 1e-3:
        k = al*gap/(20*lam[0]); th = k/eta*rng.uniform(.01, 1)
        lhs = np.log(np.mean(np.exp(th*((W[:, 1:]**2).sum(1)-e))))
        assert lhs <= -th*eta*al*gap*e/2+1.25*th*eta**2*lam[0]+1e-12

# --- family of Theorem 1
def family(l1, l2):
    m = math.floor(l1/l2+1e-12); p = l1+m*l2
    return m, p, sq(l1/p), sq(m*l2/p)
def sample(l1, l2, R):
    m, p, c, s = family(l1, l2); k = math.ceil((1-p)/l2-1e-9) if p < 1-1e-12 else 0
    x = np.zeros((R, 1+m+k)); act = rng.random(R) < p; i = np.arange(R)
    x[:, 0] = c*act; j = rng.integers(0, m, R); x[i, 1+j] = s*act*rng.choice([-1., 1.], R)
    if k: x[i, 1+m+rng.integers(0, k, R)] += ~act
    return x
for l1, l2 in [(.5, .25), (.5, .4), (.2, .15), (.1, .03)]:
    m, p, c, s = family(l1, l2); assert 1/3 < s*s <= .5+1e-12 and p <= 2*l1+1e-12 and (c*s)**2 >= 2/9
    x = sample(l1, l2, 400000); A = x.T@x/len(x)
    assert np.allclose((x**2).sum(1), 1) and abs(A[0, 0]-l1) < 5e-3 and abs(A[1, 1]-l2) < 5e-3
    assert np.linalg.eigvalsh(A)[-2] < l2+8e-3 and abs(A-np.diag(np.diag(A))).max() < 5e-3
    for _ in range(3000):  # Lemma 5: one of the two signs moves b
        w = rng.normal(size=1+m)*rng.choice([1, .01, 1e-4], 1+m); w *= sq(1+rng.uniform(0, .2))/np.linalg.norm(w)
        eta = 10**rng.uniform(-4, ln(.4)/ln(10)); x = np.zeros((2, 1+m)); x[:, 0] = c; x[:, 1] = s, -s
        M = np.linalg.norm(step(np.repeat(w[None], 2, 0), x, eta)[:, 1:], axis=1).max()
        if M <= .1: assert eta*c*s <= M/(sq(1-4*M*M)*(1-8*M*M))+1e-12

# --- constants of Theorem 1 at eps0 = 1e-12 (all monotone in eps)
e0 = 1e-12; eta = 1.2*sq(e0)/sq(2/9); assert eta**2 <= 6.5*e0
v = 128+6.5/2; Eb = 144+1.0001*v; assert Eb <= 276
z = 1+eta; Dvar = 2/3*(1-ex(-2*z))/(2*z)*128
r = sq(1+eta/2)+.04; kurt = 3+1.44/Dvar
small = sq(1-(1-4*r*r/Dvar)**2/kurt)
R = v*(6.5+25*Eb)*e0/.02**2 + (v/2*sq(Eb)*e0+z*Eb/2*sq(e0))/.02 + 4*Eb*e0
p2 = 1-small-R; th = z+v*e0/2+1e-9
var1 = 1.0001*v*(ex(2*th)-1)/(2*th); q = 12-1.0001*ex(th); p1 = q*q/(var1+q*q)
x = 130*e0; expo = .25*(1+64*e0)/(1-x)
reg1 = 16*1.01*128*e0**(1-2*expo); print("Thm1 success: noise case", p2, "far case", p1, "slow case", 1-reg1)
assert min(p1, p2, 1-reg1) >= 1/8 and e0**expo/4 > 1.01*sq(e0)
# --- constants of Lemma 3 / Theorem 2
assert ex(.125)/1.3+max((1.3/d)**-3.6/d for d in np.linspace(1e-6, .5, 9999)) <= 1
for a in np.linspace(.01, .5, 50):
    E = a*a/4; assert 1.25*E*ln(2/E)/20/ln(2.6)+1.25*(a**3/140)**2 <= .05*a
for d in [.5, .1, 1e-3]:
    S = sum(2.**-i*(ln(1.3/d)+(i+1)*ln(2)) for i in range(200))
    S += .5*(ln(1.3/d)+2*ln(2)); assert 2*320*ln(4)*S <= 2300*(ln(1/d)+2)-600

# --- simulations of the full rule
def run(l1, l2, etas, R, w0=None, every=None):
    n = sample(l1, l2, 1).shape[1]; w = np.zeros((R, n)); w[:, 0] = sq(.75); w[:, 1] = .5; out = []
    for t, h in enumerate(etas):
        w = step(w, sample(l1, l2, R), h)
        if every and (t+1) % every == 0: out.append(1-w[:, 0]**2/(w**2).sum(1))
    return np.array(out) if every else 1-w[:, 0]**2/(w**2).sum(1)
l1, l2 = .5, .25; gap = l1-l2
# Theorem 2(a) with its literal constants
eps, dl, al = .05, .1, .5
h = al*gap/(20*l1)*eps/(2*ln(1.3/dl)); T = math.ceil(2/(h*al*gap)*ln(2/eps))
e = run(l1, l2, [h]*T, 40); print("Thm2a eta", h, "T", T, "fail", np.mean(e > eps)); assert np.mean(e > eps) <= dl
# best constant step against halving epochs: time to reach failure rate <= 1/4 (practical constants)
rows = []
for eps in [1e-2, 3e-3, 1e-3]:
    best = 1e18
    for mult in [.5, .8, 1.2, 1.7]:
        h = mult*eps*gap/l1; ev = max(1, int(.05/(h*gap)))
        N = int(1.0*ln(1/eps)/(h*gap)); E = run(l1, l2, [h]*N, 400, every=ev)
        ok = np.nonzero(np.mean(E > eps, 1) <= .25)[0]
        if len(ok): best = min(best, (ok[0]+1)*ev)
    et, E = [], .25   # epochs: target E, step .8*E*gap/l1, length 0.9/(h*gap)
    K = math.ceil(ln(.25/eps)/ln(2)); E = eps*2**K
    while E > eps*.99:
        h = .8*E*gap/l1; et += [h]*int(.9/(h*gap)); E /= 2
    f = np.mean(run(l1, l2, et, 400) > eps); rows.append((eps, best*eps*gap**2/l1, len(et)*eps*gap**2/l1, f)); print("eps %g  const T* %.2f  epochs T* %.2f (fail %.2f)" % rows[-1])
assert rows[-1][1] > rows[0][1]*1.2 and abs(rows[-1][2]/rows[0][2]-1) < .1 and max(r[3] for r in rows) <= .3
# a step far above eps*gap/l1 never reaches eps
eps = 1e-3; E = run(l1, l2, [128*eps*gap/l1]*4000, 400, every=200); print("large step, min failure over time", np.mean(E > eps, 1).min()); assert np.mean(E > eps, 1).min() >= 1/8
print("ok %.0fs" % (time.time()-t00))
