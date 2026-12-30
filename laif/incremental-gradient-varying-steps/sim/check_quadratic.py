"""Checks for Theorems 3 to 5 (quadratic F) of proofs/PROOFS.md on concrete instances. mu = G = 1 throughout."""
import numpy as np
from math import log, exp, pi, sqrt, e as E
rng = np.random.default_rng(1)

def weights(eta, h):
    """w_t(h) = eta_t prod_{s>t}(1-eta_s h), and Q_0..Q_T"""
    Q = np.append(np.cumprod((1 - h*eta)[::-1])[::-1], 1.0)
    return eta*Q[1:], Q
V = lambda w: np.abs(w - np.median(w, axis=-1, keepdims=True)).sum(-1)   # max of sum a_i w_i, |a|<=1, sum a = 0
def poly(T, Lam):
    u = T - np.arange(1, T+1.); return 3*Lam/(T*(T+1)*(T+2))*(u+1)*(u+2)
def geom(n, K, kap, R):
    return np.exp(-R/K)/(2*kap)*np.exp(-R/(n*K)*np.arange(n*K))

# representation, vector case, different order in each epoch
n, K, d = 5, 4, 3; H = np.diag([1, 3, 7.]); a = rng.normal(size=(n, d)); a -= a.mean(0)
eta = rng.random(n*K)/7; o = np.concatenate([rng.permutation(n) for _ in range(K)]); x0 = rng.normal(size=d); x = x0.copy()
for t in range(n*K): x = x - eta[t]*(H@x + a[o[t]])
for k in range(d):
    w, Q = weights(eta, H[k, k]); assert abs(x[k] - Q[0]*x0[k] + w@a[o, k]) < 1e-12

print("Thm 3: n K kappa Lam | noise gap*K^2 (worst order in every epoch) | proved")
for n, K, kap, Lam in ((6, 4, 8, 1), (24, 16, 32, 2), (64, 16, 100, 3), (200, 50, 1000, 3), (40, 100, 200, 5), (2, 3, 2, 1)):
    T = n*K; assert T >= 3*kap*Lam
    eta = poly(T, Lam); assert eta.max() <= 1/kap + 1e-15 and abs(eta.sum() - Lam) < 1e-9
    C = 4.262 + 22.5/sqrt(T); u = np.arange(2, T); b = 3*Lam/(T*(T+1)*(T+2))
    assert (np.sqrt(u+1)*(u+2)/((u-1)**1.5*np.sqrt(u))).sum() <= 2*sqrt(T) + 10.2
    tot = 0; worst = 0; hs = np.geomspace(1, kap, 200)
    sup = np.zeros(T-1)
    for h in hs:
        w, Q = weights(eta, h); sup = np.maximum(sup, sqrt(h)*np.abs(np.diff(w)))
        worst = max(worst, h/2*V(w.reshape(K, n)).sum()**2)
        assert h*Q[0]**2 <= exp(-2*Lam)*(1+1e-9)
    assert sup.sum() <= C*sqrt(b*T)
    bound = .75*C*C*Lam/K**2; assert worst <= bound
    print(n, K, kap, Lam, "| %.3f | %.1f" % (worst*K*K, bound*K*K))

# Thm 4, modulus lemma
ph, z = np.meshgrid(np.linspace(-pi/3, pi/3, 101), np.linspace(0, .5, 101))
assert (np.abs(1 - z*np.exp(1j*ph)) <= np.exp(-z/4) + 1e-14).all()
print("Thm 4: n K kappa R | noise amplitude^2 (fixed order, worst a) | proved | G^2/K")
for n, K, kap, R in ((400, 10, 20, 8.3), (64, 16, 2, 7.), (1200, 12, 24, 10.), (2500, 40, 80, 13.), (3000, 64, 128, 13.), (900, 100, 200, 12.)):
    T = n*K; assert log(T) <= R <= K and T >= 24*kap*R, (n, K, kap)
    eta = geom(n, K, kap, R); Gam = T/(kap*R); B = 2*pi**2/3*K/R; worst = 0
    ext = np.exp(-R/K)/(2*kap)*np.exp(-R/T*np.arange(6*T if T < 2e4 else 3*T))
    for h in np.geomspace(1, kap, 60):
        w, Q = weights(eta, h); W = w.reshape(K, n).sum(0); worst = max(worst, h*V(W)**2)
        assert h*Q[0]**2 <= exp(-.29*Gam)
        wi, Qi = weights(ext, h); Wi = wi.reshape(-1, n).sum(0)
        assert np.ptp(Wi) <= 2*(1.32/(2*kap)*exp(-h*Gam/48) + 10.8*exp(-B)/(n*h)) + 1e-12
        assert Qi[T] >= .5 and np.all(np.diff(wi[T:]) <= 1e-18)
    bound = (1.32*n/kap*exp(-Gam/48) + 21.6*exp(-B) + n/(2*sqrt(kap))*exp(-R))**2
    assert worst <= bound
    print(n, K, kap, R, "| %.2e | %.2e | %.2e" % (worst, bound, 1/K))

# a cell of the regime K <= kappa/2 where the PROVED bound is below 1/(32 K), the constant of the first instance in Theorem 3.1
n, K, kap, R = 14400, 64, 128, 15.; T = n*K; Gam = T/(kap*R); assert log(T) <= R <= K <= kap/2 and Gam >= 24
bound = .5*((1.32*n/kap*exp(-Gam/48) + 21.6*exp(-2*pi**2/3*K/R) + n/(2*sqrt(kap))*exp(-R)) + exp(-.145*Gam)/sqrt(K))**2
worst = max(h/2*V(weights(geom(n, K, kap, R), h)[0].reshape(K, n).sum(0))**2 for h in np.geomspace(1, kap, 15))
assert worst <= bound < 1/(32*K); print("certified cell", (n, K, kap), "observed %.1e proved %.1e 1/(32K) %.1e" % (worst, bound, 1/(32*K)))

def schedules(T, n, kap, epochwise=False):
    K = T//n; m = K if epochwise else T
    s = (m - np.arange(m))/m
    L = [np.full(m, c) for c in (1/kap, min(1/kap, 1/T), min(1/kap, 4/T))]
    L += [np.minimum(1/kap, c/T*s**p) for c in (2, 6, 20) for p in (1, 2, 4)]
    L += [np.exp(-R*(1-s))/kap for R in (1, 3, 8, 15)] + [rng.random(m)**q/kap for q in (1, 4, 12)]
    L += [np.where(rng.random(m) < .1, 1/kap, 0), np.minimum(1/kap, 1/(1+np.arange(m)*(n if epochwise else 1)))]
    L += [np.where(np.arange(m) < m//2, 1/kap, .3/(kap*K))]
    return [np.repeat(l, n) if epochwise else l for l in L]

mb = 9e9; mc = 9e9; md = 9e9
for n, K, kap in ((2, 5, 10), (4, 16, 32), (7, 9, 18), (32, 12, 24), (50, 8, 40), (3, 40, 90)):
    T = n*K
    for eta in schedules(T, n, kap):
        # 5a start term
        assert weights(eta, 1.)[1][0]**2 >= 16.**(-T/kap)*(1-1e-9)
        # 5b worst order per epoch
        w1, _ = weights(eta, 1.); w2, Q = weights(eta, 2.); q = Q[n::n]; P = np.divide(Q[:-1:n], q, out=np.zeros(K), where=q > 0)
        S = V(w1.reshape(K, n)) + V(w2.reshape(K, n)); lo = .0032*q*(1-P)**2; assert (S >= lo - 1e-15).all()
        if (lo > 1e-12).any(): mb = min(mb, (S/np.maximum(lo, 1e-300))[lo > 1e-12].min())
    a = np.zeros(n); a[:n//2] = 1; a[n-n//2:] = -1                     # one fixed order, one fixed function
    for eta in schedules(T, n, kap, True):
        w, Q = weights(eta, 1.); g1 = Q[0]**2/(2*K*K); g2 = (w@np.tile(a, K))**2/2
        q = Q[n::n]; P = np.divide(Q[:-1:n], q, out=np.zeros(K), where=q > 0)
        assert abs(w@np.tile(a, K)) >= (q*(1-P)**2).sum()/6 - 1e-14
        assert g1 + g2 >= 1/(1200*K*K); mc = min(mc, (g1+g2)*K*K)
print("5b: smallest ratio lhs/rhs per epoch %.1f ; 5c: smallest gap*K^2 %.4f (proved 1/1200)" % (mb, mc))
# 5d Chebyshev growth, small T
for n, K, kap in ((2, 3, 4), (3, 3, 9), (4, 3, 6)):
    T = n*K
    for eta in (geom(n, K, kap, 3.), poly(T, 1)*min(1, 1/(kap*poly(T, 1).max())), np.full(T, 1/kap)):
        rho = eta[-1]*kap; best = max(V(weights(eta, h)[0].reshape(K, n).sum(0))**2*h/2 for h in np.linspace(1, kap, 400))
        assert best >= (rho/8)**(2*T)/(2*kap)

print("all checks passed")
