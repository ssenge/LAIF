"""Checks for PROOF.md. Sympy/Fraction = exact; everything marked FLOAT is a cross-check only."""
import itertools, math
from fractions import Fraction as F
import numpy as np, sympy as sp
from scipy.optimize import minimize
rng = np.random.default_rng(7)

def value(N, m, c):                      # Theorem 1
    if N <= 2*m: return c
    if c*N <= (N-m)*(N-2*m): return c*m*m/((N-m)**2-c*N)
    return c-F((N-2*m)**2, N)

# --- exact: closed form, optimal A, kink, Corollary 1, Theorem 2 (comparison with classical particles)
N, m, c, A, r = sp.symbols('N m c A r', positive=True)
g = c*A**2-((N-m)*A-m)**2/N
A0 = m*(N-m)/((N-m)**2-c*N)
assert sp.simplify(sp.diff(g, A).subs(A, A0)) == 0
assert sp.simplify(g.subs(A, A0)-c*m**2/((N-m)**2-c*N)) == 0
assert sp.simplify(g.subs(A, 1)-(c-(N-2*m)**2/N)) == 0
assert sp.simplify(A0.subs(c, (N-m)*(N-2*m)/N)-1) == 0
assert sp.simplify((c*m**2/((N-m)**2-c*N)).subs({m: 1, c: 1})-1/(N**2-3*N+1)) == 0
u = (N-2*m)**2/N
poly = c**2-(N-2*m+r)*c+r*(N-m)**2/N
assert sp.simplify(c*m**2-(c-r)*((N-m)**2-c*N)-N*poly) == 0
assert sp.simplify(((N-2*m+r)**2-4*r*(N-m)**2/N).subs(r, u)) == 0

# --- exact: the reference-arm state is an eigenvector with eigenvalue M (all m-subsets + idle)
def eig_exact(N, m, c):
    M = value(N, m, c); A = F(m*(N-m))/((N-m)**2-c*N); assert 0 < A <= 1
    S = list(itertools.combinations(range(N), m)); eta = (1-A)/2
    w = [(1-eta)/len(S)]*len(S)+[eta]                 # |psi|^2; vectors stored divided by sqrt(w)
    psi = [F(1)]*len(w); phi = psi[:-1]+[F(-1)]
    ps = [[-F(1) if j < len(S) and i in S[j] else F(1) for j in range(len(w))] for i in range(N)]
    ip = lambda x, y: sum(a*b*q for a, b, q in zip(x, y, w))
    out = [c*ip(psi, phi)*p for p in psi]
    for q in ps:
        k = ip(q, phi); out = [o-k*x for o, x in zip(out, q)]
    assert out == [M*x for x in phi]
for a in [(4,1,F(1)),(5,1,F(1)),(9,1,F(1)),(7,1,F(5,2)),(6,2,F(1)),(7,2,F(1)),(8,3,F(1)),(7,2,F(2,3)),(8,3,F(5,4))]:
    if a[2]*a[0] <= (a[0]-a[1])*(a[0]-2*a[1]): eig_exact(*a)
    else: print('skipped (A=1 branch)', a)

# --- exact: a non-uniform optimal input for m=1, N=4 (Corollary 5), overlaps alpha_i rational
Ao = F(3, 5); al = [F(1, 2), F(1, 2)]            # sum 1/(1+alpha)=N/(1+A)=5/2 -> rest 7/6
al += [F(5, 7), F(5, 7)]
assert sum(1/(1+x) for x in al) == F(4)/(1+Ao)
p = [(1+Ao)/(4*(1+x)) for x in al]
assert sum(p) == 1 and sum(q*x for q, x in zip(p, al)) == Ao
def lam(psi, psis, w, c): 
    T = c*np.outer(psi, psi.conj())
    for q, wi in zip(psis, w): T = T-wi*np.outer(q, q.conj())
    return np.linalg.eigvalsh(T)
pf = np.array([float(x) for x in p]); af = np.array([float(x) for x in al])
chi = np.stack([af, np.sqrt(1-af**2)], 1)*np.sqrt(pf)[:, None]    # rotate so that phi-hat=(1,0)
ps = []
for i in range(4):
    q = chi.copy(); q[i] = [-math.sqrt(pf[i]), 0]; ps.append(q.ravel())
e = lam(chi.ravel(), ps, [1]*4, 1); assert abs(e[-1]-.2) < 1e-12 and e[-2] < 1e-12
print('non-uniform optimal p =', p, 'value', e[-1])

# --- exact: phase-only formula (Theorem 5) and bound (Theorem 6)
n, k, G, H, E = sp.symbols('n k G H E', positive=True)   # G=g_0, H=h, k=(n-1)/c
Q = sp.Matrix([[k, -sp.Rational(1, 2)], [-sp.Rational(1, 2), n*(k-1)]]); one = sp.ones(2, 1)
val = sp.simplify((one.T*Q.inv()*one)[0]/(4*k))
assert sp.simplify(val-((n+1)*k-(n-1))/(k*(4*n*k*(k-1)-1))) == 0
assert sp.simplify(val.subs(k, n-1)-n/(4*n*(n-1)*(n-2)-1)) == 0
def P1(N, c=F(1)):
    k = F(N-2)/c; return (N*k-(N-2))/(k*(4*(N-1)*k*(k-1)-1))
assert [P1(N) for N in (4, 5, 6)] == [F(3, 23), F(4, 95), F(5, 239)]
for NN in range(4, 200): assert P1(NN) < F(1, 2*(NN-2)*(NN-3)) and P1(NN) < value(NN, 1, F(1))

# --- FLOAT: free optimisation, phases only (Statements 8, 9)
def d1(v, N, c):
    x = v[:N]-(v[:N].sum()-1)/N; y = v[N:]-v[N:].mean(); r = np.sqrt(x*x+y*y+1e-18)
    return -(c-((np.sqrt((1-x)**2+y*y)-r)**2).sum())/r.sum()**2
for NN, cc in [(4, F(1)), (5, F(1)), (6, F(1)), (7, F(1)), (5, F(1, 2)), (6, F(1, 2))]:
    b = max(-minimize(d1, rng.choice([.3, 1, 3])*rng.normal(size=2*NN), args=(NN, float(cc)), options=dict(gtol=1e-11)).fun for _ in range(20))
    print('FLOAT d=1 N=%d c=%s: search %.9f  formula %.9f  bound %.6f' % (NN, cc, b, P1(NN, cc), cc**2/(2*(NN-2)*(NN-2-cc))))

# --- FLOAT: Theorem 1: m particles, one per site at most, internal dim 2, + reference arm; ascent on psi and site unitaries
def rand_opt(N, m, c, w, runs=6):
    sets = [s for j in range(m+1) for s in itertools.combinations(range(N), j)]
    dim = 2**m; L = len(sets)
    def build(v):
        z = v[:2*L*dim].reshape(2, L, dim); psi = z[0]+1j*z[1]; psi = psi/np.linalg.norm(psi)
        q = v[2*L*dim:].reshape(N, 4); q = q/np.linalg.norm(q, axis=1)[:, None]; ph = 1j
        out = []
        for i in range(N):
            a, b_, c_, d_ = q[i]; U = ph*np.array([[a+1j*b_, c_+1j*d_], [-c_+1j*d_, a-1j*b_]])
            y = psi.copy()
            for l, s in enumerate(sets):
                if i in s:
                    t = y[l].reshape([2]*m); t = np.moveaxis(np.tensordot(U, t, (1, s.index(i))), 0, s.index(i)); y[l] = t.ravel()
            out.append(y.ravel())
        return psi.ravel(), out
    # ph=i: SU(2) times i contains +-Z, the reflection used by the optimum
    f = lambda v: -lam(*build(v), w, c)[-1]
    return max(-minimize(f, rng.normal(size=2*L*dim+4*N), options=dict(maxiter=300)).fun for _ in range(runs))
for NN, mm, cc in [(4, 1, 1.), (5, 1, 1.), (5, 1, 3.), (5, 2, 1.), (6, 2, 1.)]:
    b = rand_opt(NN, mm, cc, [1]*NN, 2 if NN < 6 else 1); v = float(value(NN, mm, F(cc)))
    print('FLOAT m=%d N=%d c=%g: search %.7f  theorem %.7f' % (mm, NN, cc, b, v)); assert b <= v+1e-9

# --- FLOAT: unequal site weights (Theorem 3)
def T3(c, w, m):
    N = len(w); w = np.array(w); best = 0
    for A in np.linspace(m/(N-m), 1, 4001):
        lo, hi = 0, A*w.max()                      # s_i=(A-lam/w_i)_+, sum s = m(1+A)
        for _ in range(60):
            md = (lo+hi)/2
            if np.maximum(A-md/w, 0).sum() > m*(1+A): lo = md
            else: hi = md
        s = np.maximum(A-lo/w, 0); best = max(best, c*A*A-(w*(A-s)**2).sum())
    return best
for w in ([1, 1, 1, 2.], [.3, 1, 1.5, 1, 1.]):
    b = rand_opt(len(w), 1, 1., w, 4); t = T3(1., w, 1); print('FLOAT weights', w, 'search %.7f theorem %.7f' % (b, t)); assert b <= t+1e-6

# --- exact: polynomials of Lemma 3 (the zero count only repeats the hand proof)
x = sp.symbols('x'); p_ = sp.symbols('p', positive=True)
bracket = 27-378*x+1728*x**2-3168*x**3+2304*x**4-512*x**5
B = 3-12*x+8*x**2; w_ = 1-2*x; C2 = (1-x)*(1-4*x)**2
assert sp.expand(27*w_*C2-B**3-x*bracket) == 0 and sp.expand(4*w_*(1-x)-1-B) == 0
assert sp.Poly(bracket, x).count_roots(0, sp.Rational(7, 50)) == 0 and 2*B.subs(x, sp.Rational(7, 50))/3 < 1
b2 = sp.diff(bracket, x, 2); a_ = sp.Rational(7, 50)
assert sp.expand(b2-(3456-19008*x+27648*x**2-10240*x**3)) == 0 and sp.diff(bracket, x).subs(x, a_) < -56 and bracket.subs(x, a_) == sp.Rational(1107188, 9765625)
assert sp.expand(1-x-C2-8*x*(1-x)*w_) == 0 and sp.simplify(1+1/p_-(4-4*p_**2)-(p_+1)*(2*p_-1)**2/p_) == 0
# --- FLOAT: Lemma 3 on a grid for two vectors, ratio of the two sides >= 1
nu = np.linspace(.004, np.pi/2-.004, 160); n0, n1, t = np.meshgrid(nu, nu, np.exp(np.linspace(-7, 7, 161)), indexing='ij')
gm = 1-np.sin(n0)**2-np.sin(n1)**2; ok = gm > 0
lhs = 1+t+np.hypot(np.sin(n0)+t*np.sin(n1), np.cos(n0)-t*np.cos(n1)); rhs = 4*(np.sin(n0)+t*np.sin(n1))*np.sqrt(np.maximum(gm, 0))
print('FLOAT Lemma 3 smallest ratio', (lhs[ok]/rhs[ok]).min()); assert (lhs[ok]/rhs[ok]).min() > 1-1e-9
print('all assertions passed')
