"""Defect of the start on the comb (larger eps) and a direct run of k combs with one hub: p = 4 against p = 2."""
import numpy as np
rng = np.random.default_rng(0)
def pmean(a, b, c, p):
    lo, hi = min(a, b, c), max(a, b, c)
    for _ in range(60):
        m = (lo+hi)/2
        s = sum(np.sign(y-m)*abs(y-m)**(p-1) for y in (a, b, c))
        lo, hi = (m, hi) if s > 0 else (lo, m)
    return (lo+hi)/2
def start(L, a): i = np.arange(L+1); return i/L + a*4*i*(L-i)/L**2
for p in (3, 4, 6):                                  # defect <= C (a/L^2 + a (aL)^(p-2))
    for L in (16, 32, 64):
        for a in (L**(-p/(p-2))/8, 1/(16*L), 1/(8*L)):
            f = start(L, a)
            g = max(f[i]-pmean(f[i-1], f[i+1], i/L, p) for i in range(1, L))
            assert -1e-12 < g <= 60*(a/L**2 + a*(a*L)**(p-2)), (p, L, a, g)
def rounds(k, l, p, a):
    F = [start(l, a if c == 0 else 0) for c in range(k)]; h = np.arange(l+1)/l; t = 0
    while max(abs(f-h).max() for f in F[:1]) > a/2:  # the other combs stay at the limit
        c, i = rng.integers(k), rng.integers(1, l); t += 1
        if c == 0: F[0][i] = pmean(F[0][i-1], F[0][i+1], i/l, p)
    return t/(k*(l-1))
for l in (8, 16):
    a = l**(-2.0)/8
    r4 = np.mean([rounds(5, l, 4, a) for _ in range(4)]); r2 = np.mean([rounds(5, l, 2, a) for _ in range(4)])
    print(l, 'rounds/l^2 at p=4:', round(r4/l**2, 3), ' rounds at p=2:', round(r2, 2)); assert r4 > 0.05*l*l and r2 < 15
print('ok')
