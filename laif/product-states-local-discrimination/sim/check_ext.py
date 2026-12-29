"""Checks for the extensions (PROOF.md, sections 5 to 7). Exact where sympy is used; numpy parts are cross-checks."""
import itertools as it, math
import numpy as np, sympy as sp
from fractions import Fraction as F

def labels(N, k): return list(it.permutations(range(N), k))
def dist(A): a = np.array(A); return (a[:, None, :] != a[None, :, :]).sum(2)
def root(G):
    w, v = np.linalg.eigh(G); return (v*np.sqrt(np.clip(w, 0, None)))@v.T

# 1. leading coefficients of S(b,a) and expansion of D = S(e)S(tt') - S(t)^2, exact power series in s
def series(N, k, top):
    A = labels(N, k); d = dist(A); n = len(A); De = [np.where(d == j, 1, 0).astype(object) if 0 < j else np.zeros((n, n), object) for j in range(top+1)]
    v = [np.array([int(i == 0 and j == 0) for i in range(n)], object) for j in range(top+1)]   # column a = A[0]
    S = [x*F(1) for x in v]
    for m in range(1, top+1):
        w = [sum((De[i]@v[j-i] for i in range(1, j+1) if i <= k), np.zeros(n, object)) for j in range(top+1)]; v = w
        c = F(1); 
        for i in range(m): c = c*(F(1, 2)-i)/(i+1)
        S = [S[j]+c*v[j] for j in range(top+1)]
    return A, d, S
def omega(a, b):   # product over cycles (1/2) and chains C(2l,l)/4^l of the partial map a_i -> b_i
    m = {x: y for x, y in zip(a, b) if x != y}; out = F(1); seen = set()
    for x in set(m)-set(m.values()):
        l = 0
        while x in m: seen.add(x); x = m[x]; l += 1
        out *= F(math.comb(2*l, l), 4**l)
    for x in m:
        if x not in seen:
            out *= F(1, 2)
            while x not in seen: seen.add(x); x = m[x]
    return out
for N, k in ((3, 2), (4, 2), (3, 3), (4, 3), (4, 4), (5, 3)):
    A, d, S = series(N, k, k)
    for i, b in enumerate(A):
        dd = d[i, 0]; assert all(S[j][i] == 0 for j in range(dd)) and S[dd][i] == omega(A[0], b) > 0
print("1 leading coefficient of every entry of G^(1/2): exact, positive")
for k in (4, 5):
    A, d, S = series(k, k, 6); ix = {a: i for i, a in enumerate(A)}; r = tuple(range(4, k))
    e, t, tt = ix[(0, 1, 2, 3)+r], ix[(1, 0, 2, 3)+r], ix[(1, 0, 3, 2)+r]
    D = [sum(S[i][e]*S[j-i][tt]-S[i][t]*S[j-i][t] for i in range(j+1)) for j in range(7)]
    print("  N=k=%d, D coefficients up to s^6:" % k, [str(x) for x in D]); assert D == [0]*6+[-2]

# 2. (4,4), cut 2|2: D has no zero for z > -1/4, z != 0 (norm polynomial, then each real root checked)
z = sp.symbols('z'); L = sp.symbols('a b c d e')
p = [1+4*z+12*z**2+24*z**3+24*z**4, 1+4*z+8*z**2+8*z**3, 1+4*z+6*z**2, 1+4*z+4*z**2, 1+4*z]
a, b, c, d_, e = L
E = sp.expand((a+9*b+4*c+9*d_+e)*(a-3*b+4*c-3*d_+e)-(a+3*b-3*d_-e)**2)
X = sp.expand(E)
for v, q in zip(L, p):      # eliminate the square roots one after the other
    P0 = sp.Poly(X, v); even = odd = 0
    for (m,), co in P0.terms():
        if m % 2: odd += co*q**((m-1)//2)
        else: even += co*q**(m//2)
    X = sp.expand(even**2-q*odd**2) if odd != 0 else sp.expand(even)
fac = sp.factor_list(sp.Poly(X, z)); Ef = sp.lambdify(z, E.subs({v: sp.sqrt(q) for v, q in zip(L, p)}), 'mpmath')
import mpmath as mp; mp.mp.dps = 60; found = []
for f, m in fac[1]:
    for rt in f.real_roots():
        if rt > sp.Rational(-1, 4) and rt != 0: found.append((sp.N(rt, 8), mp.nstr(Ef(mp.mpf(str(sp.N(rt, 60)))), 5)))
print("2 norm polynomial degree", sp.Poly(X, z).degree(), "; its real roots z > -1/4, z != 0, with the value of D*576:", found)
assert len(found) == 1 and Ef(mp.mpf(str(found[0][0]))) < -mp.mpf("0.38")
print("  sample D*576:", [(q, mp.nstr(Ef(mp.mpf(q)), 4)) for q in ('-0.24', '-0.1', '0.1', '1', '10', '1000')])

# 3. (3,2): closed form of G^(1/2), identity p t^2 - r^2 q, constant of the gap
s = sp.symbols('s'); l0, ls, al, be = sp.sqrt(1+2*s+3*s**2), 1-s, sp.sqrt(1-s), sp.sqrt((1-s)*(1+2*s)); x, y = (al+be)/2, (al-be)/2
pp, q, r, t = (l0+ls+4*x)/6, (l0-ls+4*y)/6, (l0-ls-2*y)/6, (l0+ls-2*x)/6
A = labels(3, 2)
for v in (-.45, -.2, .1, .5, .9):
    S = root(v**dist(A).astype(float)); g = {b: S[i, 0] for i, b in enumerate(A)}
    f = lambda w: float(w.subs(s, v)); assert np.allclose([g[0, 1], g[1, 0], g[0, 2], g[2, 1], g[1, 2], g[2, 0]], [f(pp), f(q), f(r), f(r), f(t), f(t)])
print("3 series p t^2 - r^2 q:", sp.series(pp*t**2-r**2*q, s, 0, 6))
n0 = 1/sp.sqrt(1500); assert sp.sqrt(sp.Rational(11, 32))*n0+n0**2/2 < sp.Rational(1, 64); print("  1/1500 constant ok")

# 4. s = -1/(N-1)
half = {s: -sp.Rational(1, 2)}; P_, Q_, R_, T_ = [w.subs(half) for w in (pp, q, r, t)]
print("4 (3,2), s=-1/2: p t^2 - r^2 q =", sp.simplify(sp.expand(P_*T_**2-R_**2*Q_)), "; f1+f2+f3 =", sp.simplify(sp.radsimp(1+R_/P_+T_/R_)), "; optimum", sp.simplify(sp.expand(P_**2)), float(P_**2))
for N, k in ((3, 2), (4, 2), (5, 2), (4, 3), (3, 3)):
    v = -1/(N-1); A = labels(N, k); G = v**dist(A).astype(float); w, U = np.linalg.eigh((1-v)*np.eye(N)+v*np.ones((N, N))); psi = (U*np.sqrt(np.clip(w, 0, None)))[:, 1:]
    Phi = np.array([np.array([psi[i] for i in b]) for b in A]); vec = [x_[0] for x_ in Phi]
    for j in range(1, k): vec = [np.kron(u, x_[j]) for u, x_ in zip(vec, Phi)]
    M = np.array(vec).T; assert np.allclose(M.T@M, G); mu = M@np.linalg.pinv(root(G), rcond=1e-7)
    sv = np.linalg.svd(mu[:, 0].reshape(N-1, -1), compute_uv=False)
    print("  N,k", N, k, "rank G", np.linalg.matrix_rank(G, 1e-9), "of", (N-1)**k, "Schmidt coefficients of mu_a", np.round(sv, 5))
# 5. cross-check on a grid: smallest |entry| of G^(1/2) relative (N>k) and D (N=k)
for N, k in ((5, 4), (6, 4)):
    A = labels(N, k); d = dist(A); w = []
    for v in (-.9/(N-1), -.1, .1, .3, .5, .7, .9): S = root(v**d.astype(float)); w.append((v, round(S[:, 0].min(), 7), round(abs(S[:, 0]).min(), 7)))
    print("5 N,k", N, k, "(s, min entry, min |entry|)", [tuple(float(q) for q in u) for u in w])
A = labels(5, 5); d = dist(A); ix = {a: i for i, a in enumerate(A)}
print("  N=k=5, (s, D/s^6)", [(v, round(float((lambda S: (S[0]*S[ix[1, 0, 3, 2, 4]]-S[ix[1, 0, 2, 3, 4]]**2)/v**6)(root(v**d.astype(float))[:, 0])), 4)) for v in (-.24, -.1, .1, .3, .5, .7, .9, .99)])
