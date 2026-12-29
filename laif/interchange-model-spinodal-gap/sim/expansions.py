"""Numerical checks of expansions used in PROOF.md: Corollary 7 (noise constants) and Lemma 11 (ratios). Floating point, not part of the proof."""
import numpy as np, math
def Lf(l, n, beta, f):                                                 # generator applied to f at one diagram, l = shifted rows
    d = len(l); out = 0.; g = 0.
    for i in range(d):
        p = l[i]/n*math.prod(1-1/(l[i]-l[k]) for k in range(d) if k != i); v = list(l); v[i] -= 1
        for j in range(d):
            if j == i or p == 0: continue
            q = math.prod(1+1/(v[j]-v[k]) for k in range(d) if k != j)/d if len(set(v)) == d else 0
            m = list(v); m[j] += 1; r = n*p*q*min(1, math.exp(beta*(l[j]-l[i]+1)/n)); D = f(m)-f(l); out += r*D; g += r*D*D
    return out, g
rng = np.random.default_rng(1)
for d in (3, 4, 5, 6):                                                  # noise of p2, Q at beta=d near u, drift removed
    n = 10**9; a = np.sort(rng.choice(np.arange(-300, 300), d, replace=False))[::-1]; a = a-(a.sum()//d); l = [int(n//d+t) for t in a]
    n = sum(l)-d*(d-1)//2; z = lambda m: np.array([t-sum(m)/d for t in m])/n
    p2 = lambda m: (z(m)**2).sum(); Q = lambda m: (z(m)**4).sum()-p2(m)**2/d
    s = p2(l)
    assert abs(n*Lf(l, n, d, p2)[0]/(2*(d*d-1)/d)-1) < 1e-2 and abs(n*Lf(l, n, d, Q)[0]/(4*(1-4/d**2)*s)-1) < 1e-2
    print(d, "n*Lp2 / (2(d^2-1)/d):", n*Lf(l, n, d, p2)[0]/(2*(d*d-1)/d), " n*LQ/(4(1-4/d^2)p2):", n*Lf(l, n, d, Q)[0]/(4*(1-4/d**2)*s))
# saddle: k top rows, spread S: n*LS at (almost) zero spread vs 2(k^2-1)/d
for d, k, r in ((5, 2, None), (7, 3, None), (7, 2, None), (4, 4, 1.)):
    beta = d if k < d else d+1.
    if k < d:
        from scipy.optimize import brentq
        r = brentq(lambda r: (k+d/(r-1))*math.log(r)-beta, 1.05, 60)
    n = 10**10; b = 1/(k*r+d-k); l = [int(n*r*b)-3*i for i in range(k)]+[int(n*b)-3*i for i in range(d-k)]; n = sum(l)-d*(d-1)//2
    S = lambda m: sum((t-sum(m[:k])/k)**2 for t in m[:k])/n**2
    print(d, k, "r", r, "n*LS/(2(k^2-1)/d):", n*Lf(l, n, beta, S)[0]/(2*(k*k-1)/d))
# Lemma 11: ratios Hdot/Q, |H|rho/Q, b.gradQ/(rho Q) for beta=d
def lemma(d, N=40000):
    w = lambda y: y*np.exp(-d*y); W = lambda y: -(y/d+1/d**2)*np.exp(-d*y); mn = [9, 0, 0, 0]
    for _ in range(N):
        t = .15/d*rng.random()+1e-2/d; v = rng.normal(size=d)
        if d % 2 == 0 and rng.random() < .7: v = np.r_[np.ones(d//2), -np.ones(d//2)]+10**rng.uniform(-3, 0)*v
        v -= v.mean(); z = t*v/np.linalg.norm(v)*math.sqrt(d); y = 1/d+z; x = w(y)
        e = np.exp(d*np.minimum.outer(y, y)); b = -(e*np.subtract.outer(x, x)).sum(1)/d
        rho = np.linalg.norm(z); Q = ((z*z-rho**2/d)**2).sum(); D = -(b*x).sum(); H = d*W(1/d)-W(y).sum(); Hd = D
        if d % 2 == 0:
            s = rho/math.sqrt(d); H -= d*W(1/d)-d/2*(W(1/d+s)+W(1/d-s)); Hd -= -(d/2)*(w(1/d+s)-w(1/d-s))*(b@z)/rho/math.sqrt(d)
        if Q < 1e-9*rho**4: continue
        mn[0] = min(mn[0], Hd/Q); mn[1] = max(mn[1], abs(H)*rho/Q); mn[2] = max(mn[2], abs(4*(b*z*(z*z-rho**2/d)).sum())/rho/Q)
    return mn[:3]
for d in (3, 4, 5, 6, 8):
    m = lemma(d); print("Lemma 11, d", d, "min H'/Q, max |H|rho/Q, max |b.grad Q|/(rho Q):", np.round(m, 4)); assert m[0] > 0
