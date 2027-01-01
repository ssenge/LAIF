"""Vectorized blob cycle. One sub-round = every vertex updates with prob DT, from the old values.
All neighbours of a vertex in layer j are layers j-1, j+1, so each layer needs one p-mean per sub-round.
shortcut: partially parallel updates instead of one vertex at a time; changes constants, compared for two DT below."""
import numpy as np, time
def g(d, p):
    a = np.abs(d)
    q = {1.5: np.sqrt, 3: np.square, 5: lambda x: np.square(np.square(x))}.get(p, lambda x: x**(p-1))(a)
    return np.copysign(q, d)
def pmean(Y, p):
    if p == 2: return Y.mean(1)
    lo, hi = Y.min(1), Y.max(1)
    for _ in range(16):
        x = (lo+hi)/2; up = g(Y-x[:, None], p).sum(1) > 0
        lo = np.where(up, x, lo); hi = np.where(up, hi, x)
    return (lo+hi)/2
def layer(m, p1): return np.r_[np.ones(m//3), -np.full(m-m//3, .5**(1/(p1-1)))].astype('f4')
def run(L, m, p1, p, eps, seed, DT=.25, cap=5000):
    """returns (rounds to osc <= eps, sup of |updated value| seen)"""
    rng = np.random.default_rng(seed); s = np.where(np.arange(L) < L//2, 1, -1).astype('f4')
    f = s[:, None]*layer(m, p1); sup = 0.
    for t in range(1, int(cap/DT)):
        x = pmean(np.concatenate([np.roll(f, 1, 0), np.roll(f, -1, 0)], 1), p); sup = max(sup, abs(x).max())
        f = np.where(rng.random(f.shape, dtype='f4') < DT, x[:, None], f).astype('f4')
        if f.max()-f.min() <= eps: return t*DT, sup
    return cap, sup
t0 = time.time()
Y = np.random.default_rng(0).random((5, 50)); x = pmean(Y, 3)
assert abs(g(Y-x[:, None], 3).sum(1)).max() < 1e-2
for p1, p2 in ((2, 3), (1.5, 2), (1.2, 2), (1.5, 3), (3, 2), (3, 5)):
    a = float(pmean(layer(3000, p1)[None], p2)[0]); assert (a > 0) == (p2 > p1)
    eps = abs(a)/2; Ls = (8, 16, 32, 64, 128)
    r2 = [run(L, 150, p1, p2, eps, 1)[0] for L in Ls]
    print(f'p1={p1} p2={p2} a={a:.3f} eps={eps:.3f} | p2 rounds L={Ls}: {r2}  /L^2: {[round(r/L/L,3) for r, L in zip(r2, Ls)]}', flush=True)
    assert 3 < r2[-1]/r2[-2] < 5.5                   # L^2 growth in the last doubling
    for m in (150, 1500, 6000):
        q = [run(L, m, p1, p1, eps, 2, cap=200) for L in Ls]
        print(f'   p1 rounds m={m}: {[r for r, _ in q]}  sup|updated|: {[round(float(s),3) for _, s in q]}', flush=True)
print('heat-equation limit of rounds/L^2: ln(16/pi)/(2 pi^2) = %.4f' % (np.log(16/np.pi)/(2*np.pi**2)))
print('DT check (2,3), L=16, p2 rounds:', [(d, run(16, 150, 2, 3, 0.121/2, 1, d)[0]) for d in (.25, .05)])
print('ok %.0fs' % (time.time()-t0))
