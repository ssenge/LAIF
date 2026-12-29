"""Checks for proofs/BASINS.md: formulas (asserts) and finite-N trajectories. Simulations test finite N only."""
import numpy as np
A = np.sqrt
def m(k, sph): return 2*k/(1+A(1+4*k*k)) if sph else k                 # tilted mean overlap
def I(g, sph): return -.5*np.log(1-g*g) if sph else g*g/2
def psi(k, sph): return k*m(k, sph)-I(m(k, sph), sph)
def gbar(a, sph): return A(1-np.exp(-2*a)) if sph else A(2*a)
def phi(a, s, l, sph):
    return (a+psi(l*s, sph))/l if I(m(l*s, sph), sph) < a else s*gbar(a, sph)
def h(a, s, l, sph): return phi(a, s, l, sph)/s

# formulas
g = np.linspace(-.99999, .99999, 400001)
for k in (.1, .7, 2.):
    assert abs((k*g-I(g, True)).max()-psi(k, True)) < 1e-6
    r = A(1+4*k*k); assert abs(psi(k, True)-.5*(r-1-np.log((1+r)/2))) < 1e-12   # (C3)
for sph in (0, 1):
    for a in (.05, .1, .3, .45):
        for l in (.3, .8, 1., 1.3, 2., 5.):
            hs = [h(a, s, l, sph) for s in np.linspace(.01, 3, 500)]
            assert all(x >= y-1e-12 for x, y in zip(hs, hs[1:])) and min(hs) >= gbar(a, sph)-1e-12
            if sph and l > 1:                                            # fixed point of s -> m(l s)
                st = A(1-1/l); assert abs(m(l*st, 1)-st) < 1e-12
                assert (I(st, 1) < a) == (l < np.exp(2*a))
                if l < np.exp(2*a): assert abs(h(a, st, l, 1)-(a+l-1-.5*np.log(l))/A(l*(l-1))) < 1e-12
rng = np.random.default_rng(1)
for _ in range(20000):                                                   # step 2 inequality, Theorem 1(b)
    a = rng.uniform(0, .5); w = np.sort(rng.dirichlet(np.full(6, .3)))[::-1]
    l = rng.uniform(A(1-min(1, 1-2*a)), 6)                               # l with a < alpha_1(l)
    if l < 1 and a >= l*(1-l/2): continue
    s2 = (w*w).sum(); s = A(2*a+s2)
    if l*s >= A(2*a): assert phi(a, s, l, 0) <= 2*a+w[0]/2+1e-12
    assert phi(a, A(1+2*a), l, 0) < 1+2*a

# simulation: fraction (first step wins, finally at pattern 1, finally at 0)
def run(sph, N, a, l, rho, c, eta=1., trials=25, steps=60):
    P = int(np.exp(a*N)); one = fin = zero = 0
    for _ in range(trials):
        X = rng.standard_normal((P, N))
        X *= A(N)/np.linalg.norm(X, axis=1)[:, None] if sph else 1
        e = X[0]/np.linalg.norm(X[0]); v = rng.standard_normal(N); v -= v@e*e; v /= np.linalg.norm(v)
        x = rho*A(N)*(c*e+A(1-c*c)*v)
        for t in range(steps):
            q = l*(X@x); w = np.exp(q-q.max()); w /= w.sum()
            one += (t == 0 and w[0] > .5); x = (1-eta)*x+eta*(w@X)
        fin += ((x-X[0])**2).mean() < .1; zero += (x**2).mean() < .1
    return one/trials, fin/trials, zero/trials
def show(name, *z, **k):
    r = run(*z, **k); print(f"{name:42s} {z} {k} h(rho)={h(z[2], z[4], z[3], z[0]):.3f} -> {r}"); return r
r = show("Gauss, l>1, small rho, fails", 0, 100, .1, 1.5, .05, .75);          assert r[0] == 0 and r[1] > .9
r = show("Gauss, same, eta=.5", 0, 100, .1, 1.5, .05, .75, eta=.5, steps=120); assert r[0] == 0 and r[1] > .9
r = show("Sphere, l>1, small rho, fails", 1, 100, .1, 2., .05, .75);           assert r[0] == 0 and r[1] > .9
r = show("Gauss, rho=1, c<sqrt(2a)", 0, 100, .1, 1.5, 1., .2);                 assert r[1] == 0
r = show("Sphere, rho=1, c<c*", 1, 100, .1, 2., 1., .2);                       assert r[1] == 0
r = show("Gauss, l<1, near condensation", 0, 100, .1, .5, .5, .3);              assert r[1] == 0   # condensation gap only 1.9 nats: some runs end at another pattern
r = show("Gauss, l<1, tight", 0, 100, .1, .25, .5, .3);                        assert r[1] == 0 and r[2] == 1
r = show("Gauss, l<1, one step", 0, 100, .1, .5, .5, .9);                      assert r[1] > .9
r = show("Sphere, parameters of F.3 in [1], below", 1, 100, .1, .2, 1., .35, eta=.5); assert r[1] == 0 and r[2] == 1
print("ok")
