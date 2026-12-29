"""Checks for PROOF.md. Exact (sympy) for the algebra, floating point only as cross-check. Run: python check.py"""
import itertools as it, math
import numpy as np, sympy as sp

k, x, z, r, s, t = sp.symbols('k x z rho s t', real=True)
ff = math.factorial

# ---------- exact: eigenvalues of G for N=k on trivial, standard, sign, sign*standard (Lemma 5)
def ptriv(K, z): return sum(sp.Integer(ff(K))/ff(K-j)*z**j for j in range(K+1))
def pstd(K, z): return 1+sum(sp.Integer(K*ff(K-2))/ff(K-1-j)*z**j for j in range(1, K))
def psgn(K, z): return 1+K*z
def psst(K, z): return 1+K*z+K*z**2
def sgn(p): return (-1)**sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1, len(p)))
for K in range(3, 7):
    e = [0]*4
    for p in it.permutations(range(K)):
        fx = sum(p[i] == i for i in range(K)); m = s**(K-fx); g = sgn(p); c = sp.Rational(fx-1, K-1)
        for i, w in enumerate((1, c, g, g*c)): e[i] += w*m
    for v, f in zip(e, (ptriv, pstd, psgn, psst)):
        assert sp.simplify(v-(1-s)**K*f(K, s/(1-s))) == 0
print("Lemma 5 eigenvalues exact, k=3..6")

# ---------- exact: z>0, coefficientwise y_t >= (1+2z) y_s
for K in range(3, 41):
    N = sp.expand(ptriv(K, z)-pstd(K, z))
    c = sp.Poly(sp.expand(N*psst(K, z)-(1+2*z)*K*z**2*pstd(K, z)), z).all_coeffs() 
    assert all(a >= 0 for a in c)
j = sp.symbols('j'); T = k-j
br = (j-1)*(T+2)*(T+1)+k*(j-2)*(T+2)+k*(j-3)-(k*(T+2)+2*k)
assert sp.expand(br-((j-1)*(T+2)*(T+1)+k*(j-3)*(T+2)+k*(j-5))) == 0
q = sp.factor((2-2*r**2+r**4)*(2*r+1)**2-r**2*(4-r)**2); quo = sp.cancel(q/(1-r)**2)
print("rho polynomial:", q)
assert sp.Poly(quo, r).count_roots(0, 1) == 0 and quo.subs(r, sp.Rational(1, 2)) > 0
# ---------- exact: z=-x<0
L = sp.expand((1+(k-1)*x)*(1-k*x+k*x**2)+k*x**2)
assert sp.expand((1-(k-1)*x+k*x**2)*(1+(k-2)*x)-L-x**2*(k-2-k*x)) == 0
n = sp.symbols('n')
assert sp.expand((1-x)*(1+(n+1)*x)-(1+(n-1)*x)-x*(1-(n+1)*x)) == 0
rp = (2*(k-1)-(k-2)*r)/(2*r+k-2); dl = lambda u: (u-1)**2/(u**2+k-1)
assert sp.simplify(dl(rp)-dl(r)) == 0 and sp.simplify(rp-1-k*(1-r)/(2*r+k-2)) == 0
print("sign lemma algebra exact")

# ---------- floating point: matrices
def gram(N, K, s):
    A = list(it.permutations(range(N), K)); a = np.array(A)
    return A, s**(a[:, None, :] != a[None, :, :]).sum(2).astype(float)
def sqrtm(G):
    w, v = np.linalg.eigh(G); assert w[0] > 0
    return (v*np.sqrt(w))@v.T, (v/np.sqrt(w))@v.T
grid = lambda N: [q*(1/(N-1)) for q in (-.95, -.5, -.1)]+[.05, .2, .4, .555, .7, .95]
for K in (3, 4, 5):   # N=k: K^2 is not proportional to the block G_mm; block eigenvalue formula; sign of delta_t-delta_s
    for S0 in grid(K):
        A, G = gram(K, K, S0); S, _ = sqrtm(G); I = [i for i, a in enumerate(A) if a[0] == 0]
        Kb = S[np.ix_(I, I)]; Gb = G[np.ix_(I, I)]; one = np.ones(len(I)); sg = np.array([sgn(A[i]) for i in I])
        gam = [(v@Kb@v/len(I))**2/(v@Gb@v/len(I)) for v in (one, sg)]
        Z = S0/(1-S0); d = []
        for a, b in ((ptriv, pstd), (psgn, psst)):
            u = math.sqrt(a(K, Z)/b(K, Z)); d.append(1-(K-1)*(u-1)**2/(K*(u*u+K-1)))
        assert np.allclose(gam, d) and (gam[1]-gam[0])*S0 > 0
print("block formula and strict sign: k=3,4,5 on grid")
for N, K in ((3, 2), (4, 2), (5, 2), (4, 3), (5, 3), (5, 4)):   # N>k
    worst = 9
    for S0 in grid(N):
        A, G = gram(N, K, S0); S, C = sqrtm(G); ix = {a: i for i, a in enumerate(A)}; a = tuple(range(K))
        assert np.ptp(np.diag(S)) < 1e-9
        rho = S[ix[(K,)+a[1:]], 0]/S[0, 0]; assert abs(rho) > 1e-6
        M = np.zeros((N, N**(K-1)))   # coefficients of mu_a in the basis psi_i x psi_r
        for b, i in ix.items(): M[b[0], int(sum(v*N**p for p, v in enumerate(b[1:])))] = C[i, 0]
        L0 = np.linalg.cholesky((1-S0)*np.eye(N)+S0*np.ones((N, N))); R = L0
        for _ in range(K-2): R = np.kron(R, L0)
        sv = np.linalg.svd(L0.T@M@R, compute_uv=False); assert abs((sv**2).sum()-1) < 1e-8
        worst = min(worst, sv[1])
    print("N,k", N, K, "min second Schmidt coefficient of mu_a over grid: %.2e" % worst); assert worst > 1e-5
# ---------- the trap at (3,3): sqrt(G) column is itself a product function at one s
f = (2+4*t**3)**3-(2+3*t+t**3)**2*(1+3*t**4+2*t**6)
roots = [u for u in sp.real_roots(sp.Poly(f, t).sqf_part()) if -.5 < u < 1 and u != 0]
for u in roots:
    u = u.evalf(20)
    ss = float((2*u**3+3*u**4+u**6)/(2*u**2+4*u**5)); A, G = gram(3, 3, ss); S, _ = sqrtm(G); _, H = gram(3, 3, float(u))
    print("(3,3) special point theta=%.6f s=%.6f, |S/S11-G_theta|=%.1e" % (u, ss, abs(S/S[0, 0]-H).max()))
