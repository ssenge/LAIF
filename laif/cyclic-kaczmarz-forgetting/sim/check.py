"""Checks for proofs/PROOFS.md: explicit lower-bound vectors, and every identity/lemma of the upper bound."""
import numpy as np
from math import pi, sqrt, log, exp, tan, floor, ceil, cos
rng = np.random.default_rng(0)
Z = 23328; CD = 864
assert 432**2 == 8*Z and CD == 2*432 and 2592*4 == 10368 and 9*10368 == 4*Z and 2*648 == 36*Z/648
# numerical constants of the lower bound
assert (15/31)*(95/96)/96 > 1/201 and exp(-2*pi*tan(pi/20)) > .3695
assert .3695*.245**2/201 > 1/9100 and 352*9100 <= 3.3e6 and 4/9100 > 1/2300
assert .25*11/12/12*(4/9) > 1/118 and .25*11/12/12*(2/3) > 1/80

def real(v):   # complex row x -> real rows for x and ix, <x,z> = 0 with conjugate linear first slot
    v = np.atleast_2d(v); i = 1j*v
    return np.hstack([v.real, v.imag]), np.hstack([i.real, i.imag])

def build(N, r, T, m):
    """T real tasks of rank b=min(r,N) in R^{4N}, as in Theorem 2; returns list of row matrices."""
    b = min(r, N); n = 20*N; L = 2*(T//8); B = ceil(N/b)
    assert 2*(B*(n+2)+L) <= T and m >= N*L
    ks = list(range(-((N-1)//2), N//2+1)); z0 = ks.index(0)
    E = np.eye(2*N, dtype=complex); al = 2*pi/n
    loops = []; mods = []
    for k in ks:
        th = 2*pi*k/m; psi = abs(th)/n
        x = np.tan(psi)/(np.sin(al)+np.tan(psi)*(1-np.cos(al)))   # arg(1-x+x e^{i al}) = psi
        s = -np.sign(th) if k else 1
        u = [np.array([sqrt(1-x), sqrt(x)*np.exp(1j*s*al*j)]) for j in range(n+1)]
        p = np.prod([np.vdot(u[j], u[j-1]) for j in range(1, n+1)])
        assert abs(p/abs(p)-np.exp(1j*th)) < 1e-9 and 1+1e-12 >= abs(p) >= exp(-abs(th)*tan(pi/n))-1e-12
        loops.append(u); mods.append(abs(p))
    rmin = min(mods); assert rmin**(2*m) >= exp(-2*pi*N*tan(pi/n))-1e-9
    def emb(i, v): w = np.zeros(2*N, complex); w[2*i:2*i+2] = v; return w
    perp = lambda u: np.array([-np.conj(u[1]), np.conj(u[0])])
    h = [emb(i, loops[i][0]) for i in range(N)]; hp = [emb(i, perp(loops[i][0])) for i in range(N)]
    ct = []
    for a in range(B):
        S = list(range(a*b, min(N, (a+1)*b))); idle = [i for i in range(N) if i not in S][:b-len(S)]
        assert len(S)+len(idle) == b
        rest = [hp[i] for i in idle]
        for j in range(1, n+1): ct.append([emb(i, perp(loops[i][j])) for i in S]+rest)
        be = [np.arccos(min(1, sqrt(rmin/mods[i]))) for i in S]
        ct.append([np.cos(c)*hp[i]-np.sin(c)*h[i] for i, c in zip(S, be)]+rest)
        ct.append([hp[i] for i in S]+rest)
    g = sum(h)/sqrt(N); f = hp[z0]; de = sqrt(N/(8*m*L))
    rest = [hp[i] for i in range(N) if i != z0][:b-1]
    for j in range(1, L+1):
        a = de*min(j, L-j); ct.append([np.cos(a)*f-np.sin(a)*g]+rest)
    X = [y for c in ct for y in real(np.array(c))]
    return X+[X[-1]]*(T-len(X))

def cyc(X):
    M = np.eye(X[0].shape[1])
    for x in X: M = M-x.T@(x@M)
    return M
def worst(X, m):
    A = np.vstack(X); W = A@np.linalg.matrix_power(cyc(X), m)
    return np.linalg.norm(W, 2)**2/len(X)

for N, r, T in [(2,1,704),(3,1,1584),(4,1,2816),(6,1,6336),(4,2,1408),(6,3,2112),(6,6,1056),(5,2,2640)]:
    m = 2*N*(2*(T//8)); X = build(N, r, T, m)
    assert len(X) == T and all(x.shape == (min(r, N), 4*N) for x in X)
    assert max(np.abs(x@x.T-np.eye(len(x))).max() for x in X) < 1e-12
    F = worst(X, m)
    print(f"N={N} r={r} T={T} m={m}  F={F:.3e}  F/(NT/m)={F*m/(N*T):.4f}  F/(T sqrt(rT)/m)={F*m/(T*sqrt(r*T)):.5f}")
    assert F >= N*T/(9100*m) and F <= CD/2*T*sqrt(r*T)/m and worst(X, N) >= F-1e-12
for T in (2, 3, 7, 50):   # plane example
    for m in (T, 10*T):
        L = 2*(T//2); de = 1/sqrt(L*m); a = [de*min(j, L-j) for j in range(1, L+1)]; a += [0]*(T-L)
        F = worst([np.array([[-np.sin(t), np.cos(t)]]) for t in a], m)
        assert F >= T/(118*m)

# ---- upper bound: identities and lemmas on random, clustered and constructed tasks
def tasks(T, r, d, eps):
    base = np.linalg.qr(rng.normal(size=(d, r)))[0]
    return [np.linalg.qr(base*(1 if eps else 0)+(eps or 1)*rng.normal(size=(d, r)))[0].T for _ in range(T)]
key = 0; nn = 0
fam = [tasks(T, r, d, e) for T, r, d in [(5,1,4),(30,1,12),(60,1,30),(20,3,12)] for e in (0, .3, .03, .003)]
t = np.linspace(0, 2*pi, 80, endpoint=False)
fam += [[np.array([[np.cos(s), np.sin(s)]]) for s in t], [np.array([[np.cos(s/2), np.sin(s/2)]]) for s in t], build(2, 1, 704, 800)]
for X in fam:
    A = np.vstack(X); tau, d = A.shape; T = len(X); ra = tau//T
    H = A@A.T; mask = np.kron(np.tril(np.ones((T, T))), np.ones((ra, ra))); L = H*mask
    Li = np.linalg.inv(L); M = cyc(X); E = Li@A; Ep = Li.T@A; I = np.eye(d); D = I-M
    assert np.allclose(M, I-A.T@E) and np.allclose(E.T@E, I-M.T@M) and np.allclose(Ep.T@Ep, I-M@M.T) and np.allclose(D, Ep.T@L@E)
    J = lambda l: D@np.linalg.inv(D+l*I)
    for z in (3, 1, .3, .1, .01):   # Lemma 6
        S = np.linalg.inv(np.eye(tau)+z*L)
        assert np.isclose((2+z)*(S**2).sum()+z*((A.T@S)**2).sum(), 2*tau/(1+z)) and ((np.eye(tau)-S)**2).sum() <= z*tau/2+1e-9
        N = np.eye(tau)-S; ev, U = np.linalg.eigh(N.T@N); C = U[:, ev > .25]; Y = E@J(.1)   # Lemma 7
        assert C.shape[1] <= 2*z*tau+1e-9
        B = Y.T@(np.eye(tau)+z*L).T@C; Pi = I-B@np.linalg.pinv(B, rcond=1e-10)
        assert z*z*((L@Y@Pi)**2).sum() <= (Y**2).sum()+1e-9
    for l in (1, .1, .01):
        a = l/36; Jl, Ja = J(l), J(a); Gl = I-Jl
        assert np.allclose(Jl@(I-Ja), Gl@Ja/36) and max(np.linalg.norm(Jl, 2), np.linalg.norm(Gl, 2)) <= 1+1e-9 and (Jl**2).sum() <= tau+1e-9
        for v in (0, 1, 5, 40):   # factorization of W and Lemma 8
            Mv = np.linalg.matrix_power(M, v); X1, Y1 = Ep@(Mv@Ja).T, E@Mv@Ja; W = Mv@Mv@Jl@Ja@Ja
            assert np.allclose(W, Gl@X1.T@L@Y1/l, atol=1e-7)
            for z in (1, .1, .01, .001):
                b = 2*z*tau+np.linalg.norm(X1)*np.linalg.norm(Y1)/(l*z); key = max(key, (W**2).sum()/b); assert (W**2).sum() <= b+1e-9
    for u in (0, 1, 3, 10, 40, 200):
        Mu = np.linalg.matrix_power(M, u)
        v = max(l*np.linalg.norm(Mu@J(l))**2 for l in np.logspace(-6, 0, 25))*(u+1)/tau
        nn = max(nn, v); assert v <= Z
        De = np.linalg.norm(E@Mu, 2)**2; assert De <= CD*sqrt(tau)/(u+1)
        assert np.linalg.norm(E@Mu@(I-J(.05)), 2)**2 <= .025+1e-9
        if u: assert worst(X, u) <= (T-1)/2*De+1e-9
print(f"Lemma 8: largest ratio to the bound {key:.3f};  max l |M^u J_l|^2 (u+1)/tau = {nn:.3f} (bound {Z})")
# Corollary 6: coordinate descent against the Kaczmarz residual in reversed order
import numpy as _np
_r = _np.random.default_rng(0)
for n, d, k in ((5, 3, 4), (8, 8, 7), (12, 12, 5)):
    X = _r.normal(size=(n, d)); X /= _np.linalg.norm(X, axis=1, keepdims=True); H = X @ X.T
    C, R = _np.eye(n), _np.eye(d)
    for j in range(n): C[j] -= H[j] @ C
    for j in reversed(range(n)): R = R - _np.outer(X[j], X[j] @ R)
    Ck = _np.linalg.matrix_power(C, k)
    cd = _np.linalg.eigvalsh(Ck.T @ H @ Ck)[-1]
    kz = _np.linalg.norm(X @ _np.linalg.matrix_power(R, k), 2)**2
    assert abs(cd - kz) < 1e-9 * cd + 1e-15, (cd, kz)
print("all checks passed")
