"""Cross-checks for PROOF.md (floating point). Asserts only; prints one line per block.
Bond = (v, w, h_w-h_v, constant part of the rate, [(control sites, coefficient), ...])."""
import itertools, numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import cg

def configs(n): return ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1).astype(np.int8)
def rate(X, e):
    c = np.full(len(X), e[3], float)
    for C, b in e[4]: c += b*np.prod(X[:, list(C)], axis=1)
    return c
def moments(n, E, q):
    """per site: static value of D, N, En, value of D on this torus; Bernoulli measure of density q"""
    X = configs(n); P = q**X.sum(1)*(1-q)**(n-X.sum(1)); I = np.arange(1 << n)
    J = sum(rate(X, e)*e[2]*(X[:, e[0]].astype(float)-X[:, e[1]]) for e in E)
    st = np.zeros(1 << n); en = st.copy(); dg = st.copy(); R, C, V = [], [], []
    for e in E:
        c = rate(X, e)*(X[:, e[0]] != X[:, e[1]]); i = I[c > 0]; k = i ^ ((1 << e[0]) | (1 << e[1])); c = c[i]
        st[i] += c*e[2]**2; en[i] += c*(J[k]-J[i])**2/2; dg[i] += c; R.append(i); C.append(k); V.append(-c)
    M = coo_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(C))), (1 << n,)*2).tocsr()+diags(dg)
    x, info = cg(M, J, rtol=1e-10, maxiter=20000); assert info == 0
    s = 2*q*(1-q)*n
    return P@st/s, P@(J*J)/n, P@en/n, P@(st-2*J*x)/s
def kagome(M, K, u):
    a, b = np.array([2., 0]), np.array([1., 3**.5]); pos = [0*a, a/2, b/2]; E = []
    for x, y in itertools.product(range(M), range(K)):
        for T in ([(0, 0, 0), (0, 0, 1), (0, 0, 2)], [(0, 0, 0), (-1, 0, 1), (0, -1, 2)]):
            r = [i*a+j*b+pos[s] for i, j, s in T]; v = [3*(((x+i) % M)*K+(y+j) % K)+s for i, j, s in T]
            for p, q, w in ((0, 1, 2), (1, 2, 0), (0, 2, 1)): E.append((v[p], v[q], u@(r[q]-r[p]), 1., [((v[w],), -1)]))
    return E
def frozen_bound(n, E, q):
    """left side of (6) for this torus (triangle rule)"""
    X = configs(n); tot = 0
    for z in X:
        o = [e for e in E if not (z[e[0]] or z[e[1]] or z[e[4][0][0][0]])]
        if o:
            B = np.zeros((len(o), n)); d = np.array([e[2] for e in o]); i = np.arange(len(o))
            np.add.at(B, (i, [e[1] for e in o]), 1); np.add.at(B, (i, [e[0] for e in o]), -1)
            tot += q**z.sum()*(1-q)**(n-z.sum())*((d-B@np.linalg.lstsq(B, d, rcond=None)[0])**2).sum()
    return tot/((1-q)**2*n)
near = lambda a, b: abs(a-b) < 1e-7

# (1) one site per cell: total current of the triangular chain vanishes in every configuration
L = 12; X = configs(L); J = 0
for x in range(L):
    for p, q, w in ((0, 1, 2), (1, 2, 0), (0, 2, 1)):
        J = J+(1-X[:, (x+w) % L])*(q-p)*(X[:, (x+p) % L].astype(int)-X[:, (x+q) % L])
assert abs(J).max() == 0; print("1 triangular chain ok")
# (2) two-site chain, Theorem 4
for q in (.25, .5, .75):
    c = q*(1-q); d = 1/(2-q); n = 12; E = []
    for x in range(6):
        E += [(2*x, 2*x+1, d, 3., [(((2*x+2) % n,), -1), (((2*x-1) % n,), -1)]), (2*x+1, (2*x+2) % n, 2-d, 1., [])]
    st, N, En, D = moments(n, E, q)
    assert near(st, (3-2*q)/(2-q)) and near(N, d*d*c*c) and near(En, d*d*c*c*(7-2*q)) and 1 <= D < st
print("2 two-site chain ok")
# (3) kagome, Theorem 5 on 18 sites; Theorems 5 and 7 on 12 sites
for u in ((1., 0.), (.6, .8)):
    st, N, En, D = moments(18, kagome(3, 2, np.array(u)), .4); c = .24
    assert near(st, .6) and near(N, 3*c*c) and near(En, 3*c*c*3.6)
for q in (.02, .1, .25):
    E = kagome(2, 2, np.array([1., 0.])); lo = frozen_bound(12, E, q); D = moments(12, E, q)[3]
    assert lo <= D <= 4*(1-q)**2/(4-q); print("  kagome 12 sites", q, round(lo, 3), round(D, 3), round(4*(1-q)**2/(4-q), 3))
print("3 kagome ok")
# (4) four-site chains OR, XOR, XNOR, and the one of [15]
for (g0, g1, g2), Q in (((0, 1, 1), lambda q: 4-q*q), ((0, 1, 0), lambda q: 2+2*q*(1-q)), ((1, 0, 1), lambda q: 3-2*q*(1-q)),
                        ((2, 2, 0), lambda q: 2*(1+q)*(3-q))):  # last: chain of [15], rate 1 unless both controls occupied
    L = 11; ga = (g0-2*g1+g2)/2
    E = [(x, (x+1) % L, 1., g0/2, [(((x-1) % L,), (g1-g0)/2), (((x+2) % L,), (g1-g0)/2), (((x-1) % L, (x+2) % L), ga)]) for x in range(L)]
    for q in (.3, .5):
        c = q*(1-q); st, N, En, D = moments(L, E, q)
        assert near(st, g0/2*(1-q)**2+g1*c+g2/2*q*q) and near(N, 2*ga**2*c**3) and near(En, ga**2*c**3*Q(q))
print("4 four-site chains ok")
# (5) Theorem 8: vanishing current = both sets centrosymmetric = list
cl = lambda S: tuple(x-min(S) for x in sorted(S)); neg = lambda S: [-x for x in S]; sym = lambda S: cl(S) == cl(neg(S))
for m, R in ((2, 8), (3, 10), (4, 8), (5, 6)):
    k = 0
    for j in range(1, R+1):
        for C in itertools.combinations([x for x in range(-8, 13) if x not in (0, j)], m-1):
            A, B = (0,)+C, (j,)+C
            z = sorted([cl(A), cl(neg(B))]) == sorted([cl(B), cl(neg(A))]); T = sorted(m*c for c in C)
            if m % 2: l = any(T == sorted([2*i*j for i in range(1, p+1)]+[(m-2*i)*j for i in range(1, m-p)]) for p in range(m))
            else: l = any(T == sorted([2*i*j for i in range(1, m//2)]+[m*y-2*i*j for i in range(m//2)]) for y in C)
            assert z == (sym(A) and sym(B)) == l; k += z
    print("  m", m, "gates with zero current:", k)
print("5 classification ok")
