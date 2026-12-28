# Separately written check (floating point, not proof). Unions of disks: exact field C, exact L(mu), quadrature for A,
# U-statistic for L(nu); Lemma 3 by solving the fibre; equality family; repulsive-flow monotonicity G >= 0 (possible short proof).
import numpy as np
rng = np.random.default_rng(7)
def field(z, a, s, m):
    C = np.zeros_like(z)
    for aj, sj, mj in zip(a, s, m):
        d = z - aj; r2 = np.abs(d)**2
        C += mj*np.conj(d)/np.maximum(r2, sj**2)
    return C
def Lmu(a, s, m):
    D = np.abs(a[:,None]-a[None,:]); np.fill_diagonal(D, s*np.exp(-.25))
    return m @ np.log(D) @ m
gx, gw = np.polynomial.legendre.leggauss(40)
u = np.sqrt((gx+1)/2); w = gw/2; th = 2*np.pi*np.arange(96)/96
Q0 = (u[:,None]*np.exp(1j*th)[None,:]).ravel(); W0 = np.repeat(w/96, 96)
def A(a, s, m): return sum(mj*(W0*np.abs(field(aj+sj*Q0, a, s, m))**2).sum() for aj, sj, mj in zip(a, s, m))
def sample(a, s, m, n):
    j = rng.choice(len(a), n, p=m)
    return a[j]+s[j]*np.sqrt(rng.random(n))*np.exp(2j*np.pi*rng.random(n))
def ustat(K):  # mean and jackknife error of a symmetric U-statistic, diagonal ignored
    n = len(K); K = K.copy(); np.fill_diagonal(K, 0); r = K.sum(1)/(n-1); return r.mean(), 2*r.std()/np.sqrt(n)
def test(a, s, m, n=1500):
    a = np.array(a, complex); s = np.array(s, float); m = np.array(m, float); m /= m.sum()
    z = sample(a, s, m, n); C = field(z, a, s, m); v = np.conj(C)
    dz = z[:,None]-z[None,:]; dv = v[:,None]-v[None,:]; np.fill_diagonal(dz, 1); np.fill_diagonal(dv, 1)
    Ln, e = ustat(np.log(np.abs(dv))); L = Lmu(a, s, m); AA = A(a, s, m)
    q2, e2 = ustat(((dv/dz)**2).real)
    return AA*np.exp(2*L)/(.5*np.exp(-.5)), L+Ln+.5, e, q2/(4*AA**2)-1, e2/(4*AA**2)
assert abs(test([0],[1],[1])[0]-1) < 1e-9
def disks(k, spread):
    a, s = [], []
    while len(a) < k:
        c = spread*(rng.normal()+1j*rng.normal()); r = np.exp(rng.normal(-.7,.8))
        if all(abs(c-x) > r+t for x, t in zip(a, s)): a.append(c); s.append(r)
    return a, s, np.exp(rng.normal(0, 1.2, k))
named = {'disk':([0],[1],[1]), 'two far':([0,50],[1,1],[1,1]), 'disk+small far':([0,30],[1,.05],[.99,.01]),
 'touching pair':([0,2.001],[1,1],[1,1]), 'core+heavy tiny':([0,1.2],[1,.1],[.5,.5]),
 'ring of 24':(list(np.exp(2j*np.pi*np.arange(24)/24)),[.13]*24,[1]*24),
 'line of 20':(list(np.arange(20)),[.499]*20,[1]*20), 'line of 20 semicirc':(list(np.arange(20)),[.499]*20,np.sqrt(1.-((np.arange(20)-9.5)/10)**2)),
 'ring+centre':(list(np.exp(2j*np.pi*np.arange(24)/24))+[0],[.13]*24+[.2],[1]*24+[12])}
print('name | A e^{2L}/const (>=1) | L+Lnu+1/2 (>=0) +- | flow G/(4A^2) (>=0?) +-')
for k, c in named.items(): print('%-20s %.6f  %+.4f +- %.4f  %+.4f +- %.4f' % ((k,)+test(*c)))
mr, m3, mg = 9, (9,), (9,)
for i in range(150):
    c = disks(rng.integers(2, 9), rng.choice([.8,2,5])); t = test(*c, n=500)
    mr = min(mr, t[0]); m3 = min(m3, (t[1]/t[2], t[1])); mg = min(mg, (t[3]/t[4], t[3]))
print('150 random: min ratio(1) %.6f; worst z-score (3) %s; worst z-score flow %s' % (mr, m3, mg))
# Lemma 3: F(p) = sum s_i phi_i against V(p)-log|p|
a = np.array([0,2.3,-1+1.9j]); s = np.array([1,.8,.6]); m = np.array([.5,.2,.3])
def Uf(z):
    r = np.abs(z[:,None]-a); return (m*np.where(r > s, np.log(np.maximum(r,1e-300)), np.log(s)-.5+r**2/2/s**2)).sum(1)
def CzCb(z):
    d = z[:,None]-a; out = np.abs(d) > s
    return np.where(out, -m/np.where(out, d, 1)**2, 0).sum(1), np.where(out, 0, m/s**2).sum(1)
def F(p):
    g = np.linspace(-6, 6, 90); z = (g[:,None]+1j*g[None,:]).ravel(); pb = np.conj(p)
    for _ in range(80):
        e = field(z, a, s, m)-pb; c, b = CzCb(z); det = np.abs(c)**2-b**2+1e-14
        st = (np.conj(c)*e-b*np.conj(e))/det; z = z-st*np.minimum(1, .5/np.maximum(np.abs(st),1e-300))
    z = z[np.abs(field(z, a, s, m)-pb) < 1e-11]; R = []
    for x in z:
        if all(abs(x-y) > 1e-6 for y in R): R.append(x)
    R = np.array(R); c, b = CzCb(R)
    return (np.sign(b**2-np.abs(c)**2)*((np.conj(p)*R).real-Uf(R))).sum(), len(R)
v = np.conj(np.concatenate([field(aj+sj*Q0, a, s, m) for aj, sj in zip(a, s)])); W = np.concatenate([mj*W0 for mj in m])
for p in (.1+.05j, .2-.1j, -.15+.2j, -.3+.05j, .2+.35j, .05-.25j, 2+.1j):
    f, k = F(p); print('Lemma 3 p=%s fibre %d  F=%.4f  V-log|p|=%.4f' % (p, k, f, (W*np.log(np.abs(p-v))).sum()-np.log(abs(p))))
# equality family z + conj(p(z)), p = .3 z + .2 z^2 - .1i z^3 (checked: max |p'| < 1)
P = lambda z: z+np.conj(.3*z+.2*z**2-.1j*z**3)
assert np.abs(.3+.4*(c0 := np.exp(1j*np.linspace(0, 2*np.pi, 4000)))-.3j*c0**2).max() < 1
n = 2500; x = np.sqrt(rng.random(n))*np.exp(2j*np.pi*rng.random(n)); y = P(x); d = np.abs(y[:,None]-y[None,:]); np.fill_diagonal(d, 1)
print('equality family L (expect -.25): %.4f +- %.4f' % ustat(np.log(d)))
x = np.sqrt(rng.random(400000))*np.exp(2j*np.pi*rng.random(400000))
for z0 in (.3+.4j, -.6j): k = 1/(P(z0)-P(x)); print('C(T(z)) at', z0, k.mean().round(3), 'expect', np.conj(z0))
