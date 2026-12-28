"""Separate checks for ../PROOF.md (shares no code with the other programs).
A  exact fractions: n=3 numbers e,y at even a; 4(c) values via det*det; interval (mpmath.iv) certificate of 4(b).
B  interval check of the constants of Section 5 (needs aeta, the rest is scale free).
C  floating point: Rayleigh-Ritz in ALL polynomial functions y^p conj(y)^q of one phase sector, n=2,3,4, a=2 and a=4,
   on Gaussian space, against s >= 2-c_m (a=2) and against Theorem 2/4.  R = E/(2|f|^2) >= min(2, s_1).
D  floating point: quadrature on S^3, n=3, any a (Theorem 3 end point, crossing), and (4.1).
E  floating point: the circle inequality of 5.3 on random separated points, some near the origin."""
from fractions import Fraction as Fr
from math import factorial as f, comb, prod, pi
from itertools import permutations, product
from collections import Counter, defaultdict
import numpy as np, scipy.linalg as sl, scipy.special as sp, random
from mpmath import iv, mp
iv.dps = 40
# ---------- A
def ey(k):  # V^k = sum (-1)^(k-i) C(k,i) u^(3i) v^(3(k-i)); S^3: <|u^i v^j|^2> = i!j!/(i+j+1)!
    c = [(-1)**(k-i)*comb(k, i) for i in range(k+1)]
    m = lambda i, j: Fr(f(i)*f(j), f(i+j+1))
    e = 18*sum(c[i]**2*(m(3*i+2, 3*(k-i))+m(3*i, 3*(k-i)+2)) for i in range(k+1))
    d = [(c[i-1] if i else 0)+(c[i] if i <= k else 0) for i in range(k+2)]
    return e, sum(d[i]**2*m(3*i, 3*(k+1-i)) for i in range(k+2))
EY = {2*k: ey(k) for k in range(9)}
L = lambda q: iv.log(iv.mpf(q.numerator)/q.denominator)
def margin(a, l, side):
    a = Fr(a); t = (a-l)/2; t_ = iv.mpf(t.numerator)/t.denominator
    up = (1-t_)*L(EY[l][0])+t_*L(EY[l+2][0])
    ly = L(EY[l][1])+t_*(L(EY[l][1])-L(EY[l-2][1])) if side == 0 else L(EY[l+2][1])+(1-t_)*(L(EY[l+2][1])-L(EY[l+4][1]))
    return (L(3*a+12)+ly-up).a
for l in range(2, 14, 2):
    x0 = max(Fr(354, 100), Fr(l)); best = max((min([margin(x0, l, 0), margin(x, l, 0)]*(x > x0)+[margin(x, l, 1), margin(l+2, l, 1)]), x)
        for x in (x0+(l+2-x0)*Fr(i, 40) for i in range(41)))
    print('A 4(b) piece', float(x0), l+2, 'enclosed margin >=', mp.nstr(mp.mpf(best[0]), 8)); assert best[0] > 0
def sgn(p): return (-1)**sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1, len(p)))
for n in (3, 4, 5, 6):
    P = [(p, sgn(p)) for p in permutations(range(n))]; V2 = Counter()
    for p, s in P:
        for q, t in P: V2[tuple(x+y for x, y in zip(p, q))] += s*t
    W = Counter()
    for m, c in V2.items():
        if c:
            for i in range(n): W[m[:i]+(m[i]+2,)+m[i+1:]] += c
    g = lambda Q: sum(c*c*prod(map(f, m)) for m, c in Q.items())
    v = Fr(g(W), g(V2))-2; K = 2*n-2+2*n*(n-1); r = v*(K+3)/(2*K*(K+2))
    print('A 4(c) n', n, v, float(r)); assert r > 1
    assert v == {3: Fr(344, 11), 4: Fr(4650, 79), 5: Fr(5665848, 59941), 6: Fr(209558300, 1516387)}[n]
# ---------- B   (J_0 zero and J_1 there: bracketed by the alternating series in intervals)
J = lambda nu, x: sum((-1)**k*(x/2)**(2*k+nu)/(f(k)*f(k+nu)) for k in range(25))
lo, hi = iv.mpf('2.404825557'), iv.mpf('2.404825558'); assert J(0, lo).a > 0 > J(0, hi).b
j = iv.mpf([lo.a, hi.b]); J1 = J(1, j); eta = iv.mpf('0.04'); a = iv.mpf(255)
q = iv.exp(iv.mpf(1)/2+eta); assert 1/q < iv.sin(iv.pi*iv.mpf('0.199')); M = 2*iv.pi*(q+iv.mpf('2.5'))**2; assert M.b < 112
c = iv.mpf('0.199')*56*iv.exp(-a*eta); p = c/(1-2*c); assert p.b < 0.00043
I = 2/(j*J1); Eb = iv.mpf('0.00086'); lhs = 2*(iv.mpf(1)/3-(iv.mpf(1)/3+2*I)*Eb); rhs = 9*j*j*iv.exp(1+2*eta)/a
nmax = (iv.mpf(2)/3)/(lhs-rhs); print('B P/n <', p.b, ' int phi/Phi', I.b, ' n <=', nmax.b); assert nmax.b < 12
# ---------- C   y^p conj(y)^q, inner product <y^P,y^Q> = P! delta, with |V|^a = |V^k|^2 multiplied in
def polymul(A, B):
    R = defaultdict(int)
    for m, x in A.items():
        for n_, y in B.items(): R[tuple(i+j for i, j in zip(m, n_))] += x*y
    return dict(R)
def setup(n):
    if n == 2: return 1, {(1,): 1}, [((0,), (-1,))]
    if n == 3: return 2, {(3, 0): 1, (0, 3): -1}, None
    d = lambda i, j: {tuple(2*(t == i) for t in range(3)): 1, tuple(2*(t == j) for t in range(3)): -1}
    return 3, polymul(polymul(d(0, 1), d(0, 2)), d(1, 2)), None
def orbit(n, p, q):
    if n == 2: return {(p, q)} if (sum(p)+sum(q)) % 2 == 0 else set()
    if n == 3: return {(p, q), (p[::-1], q[::-1])} if (p[0]-q[0]-p[1]+q[1]) % 3 == 0 else set()
    e = {(p[i]+q[i]) % 2 for i in range(3)}   # tetrahedral group: even sign changes
    return {(tuple(p[i] for i in s), tuple(q[i] for i in s)) for s in permutations(range(3))} if len(e) == 1 else set()
def ritz(n, k, m, deg):
    D, V, _ = setup(n); Vk = {(0,)*D: 1}
    for _ in range(k): Vk = polymul(Vk, V)
    lf = lambda t: float(f(t))
    def ip(A, B):  # A,B dicts (p,q)->c ; <A,B>=int conj(A) B |V^k|^2
        s = 0.
        for (p, q), x in A.items():
            for (r, t), y in B.items():
                sh = tuple(p[i]+t[i]-q[i]-r[i] for i in range(D))
                for w, c in Vk.items():
                    w2 = tuple(w[i]+sh[i] for i in range(D))
                    if w2 in Vk: s += x*y*c*Vk[w2]*prod(lf(w[i]+p[i]+t[i]) for i in range(D))
        return s
    ex = [e for e in product(range(deg+1), repeat=D) if sum(e) <= deg]
    seen = set(); B = []
    for p in ex:
        for q in ex:
            if sum(p)-sum(q) == m and sum(p)+sum(q) <= deg and (p, q) not in seen:
                o = orbit(n, p, q); seen |= o
                if o: B.append({t: 1. for t in o})
    def der(A, i, bar):
        R = defaultdict(float)
        for t, c in A.items():
            e = t[bar][i]
            if e:
                h = list(t); h[bar] = tuple(e-1 if x == i else h[bar][x] for x in range(D)); R[tuple(h)] += c*e
        return dict(R)
    G = [[der(b, i, z) for i in range(D) for z in (0, 1)] for b in B]; N = len(B)
    S = np.array([[ip(x, y) for y in B] for x in B]); E = 2*np.array([[sum(ip(x, y) for x, y in zip(G[i], G[l])) for l in range(N)] for i in range(N)])
    sc = 1/np.sqrt(np.diag(S)); S *= np.outer(sc, sc); E *= np.outer(sc, sc); w, U = np.linalg.eigh(S); T = U[:, w > 1e-9]/np.sqrt(w[w > 1e-9])
    e = np.linalg.eigvalsh(T.T@E@T); return (e[1] if m == 0 else e[0])/2, N
for n, deg in ((2, 10), (3, 9), (4, 6)):
    N = n*(n-1)//2
    for m in range(0, 6):
        if m > deg or (n == 2 and m % 2): continue
        R1, nb = ritz(n, 1, m, deg)
        c = 0 if m < 2 else (n/(n+1))**.5 if m == 2 else max(0, (2*(N+n-m))/((m-1)**2+2*(N+n-m)))**.5 if m-1 <= N else 0
        R2 = ritz(n, 2, m, deg)[0]; print(f'C n={n} m={m} basis {nb}: a=2 R={R1:.5f} proved >= {2-c:.5f};  a=4 R={R2:.5f}', flush=True)
        assert R1 >= 2-c-1e-7
# ---------- D   u=sqrt(x)e^{i t/2}, v=sqrt(1-x)e^{-i t/2}, common phase integrated out by the sector
xg, wg = np.polynomial.legendre.leggauss(120); xg = (xg+1)/2; wg = wg/2
X = np.concatenate([.5-.5*xg**2, .5+.5*xg**2]); WX = np.concatenate([wg*xg]*2)
Tt = np.concatenate([pi/3*xg**2, -pi/3*xg**2]); WT = np.concatenate([wg*xg]*2)
X, Tt = np.meshgrid(X, Tt, indexing='ij'); W0 = np.outer(WX, WT).ravel()
u = (np.sqrt(X)*np.exp(.5j*Tt)).ravel(); v = (np.sqrt(1-X)*np.exp(-.5j*Tt)).ravel(); V = u**3-v**3
def sphere(a, m, deg):
    W = W0*abs(V)**a; W = W/W.sum(); F = []; G = []; seen = set()
    for p, q, r, t in product(range(deg+1), repeat=4):   # u^p v^q ubar^r vbar^t
        if p+q+r+t > deg or p+q-r-t != m or p+q+r+t < deg-1 or (p-q-r+t) % 3 or (p, q, r, t) in seen: continue
        seen |= {(p, q, r, t), (q, p, t, r)}; ff = 0; g = 0
        for P, Q, R, T in {(p, q, r, t), (q, p, t, r)}:
            z = u**P*v**Q*u.conj()**R*v.conj()**T; ff = ff+z; g = g+np.array([z*P/u, z*Q/v, z*R/u.conj(), z*T/v.conj()])
        F.append(ff); G.append(g)
    F = np.array(F); G = np.array(G); rad = np.einsum('bik,ik->bk', G, np.array([u, v, u.conj(), v.conj()]))
    S = (F.conj()*W)@F.T; E = 2*sum((G[:, i].conj()*W)@G[:, i].T for i in range(4))-(rad.conj()*W)@rad.T
    w, U = np.linalg.eigh(S); T = U[:, w > 1e-10*w.max()]/np.sqrt(w[w > 1e-10*w.max()]); e = np.linalg.eigvalsh(T.conj().T@E@T)
    lam = e[1] if m == 0 else e[0]; B = 2+3*a; return (-B+(B*B+4*lam)**.5)/2, lam
for a in (2, 2.2262, 2.5, 3, 3.06, 3.08, 3.54, 4):
    r = [sphere(a, m, 10+(m % 2)) for m in range(0, 6)]; s = (np.sqrt(a*a+16)-a)/2
    print('D n=3 a', a, 's_1 upper bounds m=0..5', [round(float(x[0]), 4) for x in r], '(4.1) lambda <=', round(36+6*s, 3), 'found', round(float(min(x[1] for x in r)), 3))
    if a <= 2.2262: assert min(x[0] for x in r) > 1
    if a >= 3.54: assert min(x[0] for x in r) < 1
# ---------- E   s=1, rho=1/3
random.seed(1); bad = 0
for _ in range(3000):
    pts = [complex(random.uniform(-.7, .7), random.uniform(-.7, .7))] if random.random() < .7 else []
    while len(pts) < 14:
        z = complex(random.uniform(-2.2, 2.2), random.uniform(-2.2, 2.2))
        if all(abs(z-w) >= 1 for w in pts): pts.append(z)
        elif random.random() < .02: break
    R = random.uniform(0.01, 3); x = R*np.exp(2j*pi*np.arange(1500)/1500); d = np.array([abs(x-z) for z in pts]); hit = (d < 1/3).any(0).mean()
    inside = any(R+abs(z) < .5 for z in pts); bad += (not inside) and hit > 2/3+2e-2
print('E violations of the 2/3 share', bad); assert bad == 0
print('ALL CHECKS PASSED')
