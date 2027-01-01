"""Numerical checks (L = M = 1, h = 0). Theorem numbers are those of proofs/PROOFS.md."""
import numpy as np
from math import ceil, log, log2, pi, sqrt
rng = np.random.default_rng(0)
nrm = np.linalg.norm

def diff(K):
    i = np.arange(K); return (i[None, :]-i[:, None]).astype(float)            # entry (k,j) = j-k
def hilb(K):
    D = diff(K); np.fill_diagonal(D, 1); Q = 1/(pi*D); np.fill_diagonal(Q, 0); return Q
def circ(K):
    D = diff(K); np.fill_diagonal(D, K/4); Q = 1/np.tan(pi*D/K)/K; np.fill_diagonal(Q, 0); return Q
def psd(K):
    Q, _ = np.linalg.qr(rng.normal(size=(K, K))); e = rng.uniform(0, 1, K)**3; e[0] = 1; return Q@np.diag(e)@Q.T
def jump(K):
    l = np.fft.fftfreq(K, 1/K); p = np.fft.ifft(np.where(abs(l) < K//4, 1, .5)).real
    return p[(-diff(K).astype(int)) % K]

def coder(B, a, x0, r):                       # the method literally, one block after the other; returns x_0..x_r
    K = len(B); x = x0.copy(); p = B@x0; z = 0*x0; X = [x0]
    for i in range(r):
        e = (B@x-p) if i else 0*x0; p = 0*x0
        for k in range(K):
            p[k] = B[k]@x; z[k] += a*(p[k]+e[k]); x[k] = x0[k]-z[k]
        X.append(x.copy())
    return np.array(X)
def coder_fast(B, a, x0, r):                  # (I+aT)x_i = (I-2aU)x_(i-1) + aU x_(i-2)
    T = np.tril(B, -1); U = B-T; I = np.eye(len(B)); S = np.linalg.inv(I+a*T); P = S@(I-2*a*U); N = S@(a*U); X = [x0, x0]
    for _ in range(r): X.append(P@X[-1]+N@X[-2])
    return np.array(X[1:])
def acoder(A, eta, x0, r):                    # literally; order 0..K-1 is the processing order
    K = len(A); y = x0.copy(); v = x0.copy(); z = 0*x0; er = 0*x0; aold = An = 0.; Y = [y]; V = [v]; Xs = [x0]; As = [0.]; aa = [0.]
    for i in range(r):
        a = (eta+sqrt(eta*eta+4*eta*An))/2; Ao, An = An, An+a
        x = (Ao*y+a*v)/An; w = x.copy(); p = 0*x0; v = v.copy()
        for k in range(K):
            p[k] = A[k]@w; z[k] += a*p[k]+aold*er[k]; v[k] = x0[k]-z[k]; w[k] = (Ao*y[k]+a*v[k])/An
        er = A@x-p; y = w; aold = a; Y.append(y); V.append(v); Xs.append(x); As.append(An); aa.append(a)
    return map(np.array, (Y, V, Xs, As, aa))
def cplx(K): return rng.normal(size=K)+1j*rng.normal(size=K)

# ---- recurrences
B = (np.eye(7)+hilb(7))/2; x0 = cplx(7)
assert np.allclose(coder(B, .6, x0, 9), coder_fast(B, .6, x0, 9))

# ---- Theorem A: Perron root, invariant functional, growth; slow instance
for K, a in ((303, 1.), (600, 3*pi/2/(log(600)-1))):
    B = (np.eye(K)+hilb(K))/2; G = -np.tril(B, -1); U = np.triu(B); assert nrm(B, 2) <= 1
    rho = lambda l: max(np.linalg.eigvals(a*(G+l*(2+l)*U)).real)-(1+l)
    lo, hi = 0., .5; assert rho(hi) >= 0
    for _ in range(25):
        m = (lo+hi)/2; lo, hi = (lo, m) if rho(m) >= 0 else (m, hi)
    l = hi; ev, W = np.linalg.eig(a*(G+l*(2+l)*U).T); w = W[:, np.argmax(ev.real)].real; w = w/nrm(w)
    x0 = B.T@w; x0 /= nrm(x0); X = coder_fast(B, a, x0, 30); S = np.cumsum(X[1:], 0)
    phi = lambda i: w@(X[i]-a*G@X[i])-l*a*w@U@X[max(i-1, 0)]
    f0 = phi(0); assert abs(abs(f0)-l*a/(1+l)*nrm(B.T@w)) < 1e-5
    for i in range(1, 12): assert abs(phi(i)/(f0*(-1/l)**i)-1) < 1e-3
    assert 1+a*nrm(G, 2) <= 2.1 and l*a*nrm(U, 2) <= .8
    for r in range(1, 30): assert 2.1*nrm(S[r])+.8*(nrm(S[r-1])+1) >= a*2**r/9
    for r in range(ceil(12/a), 30): assert max(nrm(S[r]), nrm(S[r-1])) >= 2*(r+1)
    print(f"Theorem A: K={K}, a={a:.3f}, growth per cycle {1/l:.2f}")
for a in (.01, .3, 1.):
    for r in (1, 5, 40):
        ep = min(1, 1/(4*a*r)); x = coder_fast(np.array([[ep]]), a, np.ones(1), r)
        assert x.min() >= .75-1e-12 and x.max() <= 1+1e-12
for a in (4., 9.):
    x = coder_fast(np.array([[1.]]), a, np.ones(1), 12)[1:]
    assert all(abs(x[:r].sum())/r >= 2 for r in range(1, 13))

# ---- generalized circulant spectrum (Lemma 2) and u0
def beta(K): n = np.arange(1, K); return n, 1/np.tan(pi*n/K)/K
def nu(K, s): n, b = beta(K); return np.sum(b*np.exp((1-n/K)*np.log(s+0j)))
def u0(K): n, b = beta(K); return -np.sum(b*n/K)
for K in (5, 8, 101):
    Q = circ(K); T = np.tril(Q, -1); U = np.triu(Q); assert nrm(Q, 2) <= 1+1e-12 and np.allclose(Q@np.ones(K), 0)
    for s in (.3, .9, -.4+.7j, 1.2-.3j):
        v = np.exp(-np.arange(K)*np.log(s+0j)/K); assert np.allclose((T+s*U)@v, nu(K, s)*v)
        w = v[::-1]; assert np.allclose(w@(T+s*U), nu(K, s)*w)
for K in (4, 50, 10**4, 10**6):
    assert u0(K) >= (log(K)-2.7)/pi
    for d in (.01, .2, .5): assert -nu(K, 1-d).real >= (1-d)*d*u0(K)-1e-12

# ---- Theorem B: convex quadratics, method of Theorem 6, parameter 1/a of order (log K)^(2/3)
worst = 0
for K in (8, 64, 200):
    m = ceil(log2(K)); a = 1/(8*max(2, m**(2/3)))
    for A in (jump(K), psd(K), .75*np.eye(K)+.25j*circ(K)):
        ev, W = np.linalg.eigh(A); T = np.tril(A, -1); U = A-T
        for x0 in (np.ones(K)+0j, W[:, 0], W[:, K//2], cplx(K)):
            X = coder_fast(A, a, x0/nrm(x0), 2000); S = np.cumsum(X[1:], 0)
            f = np.einsum('ij,ij->i', S.conj(), S@A.T).real/2; worst = max(worst, max(f*a/np.arange(1, 2001)))
        for _ in range(300):                  # form bounds
            z = .5+10**rng.uniform(-3, 2)+1j*rng.choice([-1, 1])*10**rng.uniform(-2, 3); s = cplx(K); s /= nrm(s)
            q = (s.conj()@A@s).real; F = z+a*z*z*q-a*(s.conj()@U@s)
            if abs(z) >= 8*a*m: assert abs(z*F) >= .45*abs(z)**2+.7*a*abs(z)**3*q
            else: assert F.real >= .3
assert worst <= 190; print(f"Theorem B: largest a r f / R^2 = {worst:.3f}")
# instability for a = 3 u0^(-2/3): scalar equation with the exact eigenvalue, by Newton steps in z = 1/(1-lambda)
def root(K, a):
    g = lambda z: z+.75*a*(z*z-1)+.25j*a*z*z*nu(K, 1-1/z**2)
    z = max(np.roots([.75*a, 1, -.75*a-.25j*a*u0(K)]), key=lambda t: t.real)
    for _ in range(60): h = 1e-6; z -= g(z)*2*h/(g(z+h)-g(z-h))
    assert abs(g(z)) < 1e-9; return z
for K in (200, 10**4, 10**6):
    a = 3*u0(K)**(-2/3); z = root(K, a); assert z.real > .5; print(f"Theorem B: K={K}, a={a:.2f}, |lambda|={abs(1-1/z):.4f}")
K = 200; a = 3*u0(K)**(-2/3); A = .75*np.eye(K)+.25j*circ(K); X = coder_fast(A, a, cplx(K), 400)
assert nrm(X[-1]) > 1e3*nrm(X[0])

# ---- Theorem C: lower bound for the accelerated method
for K in (2, 10, 100, 400):
    H = np.sum(1/np.arange(1, K+1)); om = H/(4*pi); A = .75*np.eye(K)+.25j*hilb(K); ev = np.linalg.eigvalsh(A)
    assert .5-1e-9 <= ev[0] and ev[-1] <= 1+1e-9
    w = np.ones(K)/sqrt(K); xi = np.tril(A, -1).conj().T@w-1j*om*w; assert nrm(xi) <= sqrt(2)/(4*pi)
    for eta in (.01, .1, .5, 1., 3.):
        r = 25; Y, V, X, As, aa = acoder(A, eta, w+0j, r); E = np.diff(V, axis=0, prepend=V[:1]); b = aa[:, None]*(X@A.T)
        f = np.einsum('ij,ij->i', Y.conj(), Y@A.T).real/2
        for k in range(1, r+1):
            bound = (nrm(b[k])+eta*nrm(xi)*nrm(E[k]-E[k-1]))/(eta*om)
            assert abs(w@E[k]) <= abs(w@E[k-1])+bound+1e-9*(1+nrm(V[k]))
        assert max(np.arange(r+1)**2*f) >= .0019*om**(2/3)

# ---- Theorem D: identities and estimates behind the upper bound, quadratics
ratio = 0; tr = 0
for K in (8, 64, 150):
    m = ceil(log2(K)); eta = .5/(m*m*(1+log(m)))**(1/3); L = 1+log(1/eta)
    for A in (jump(K), psd(K), .75*np.eye(K)+.25j*circ(K)):
        ev, W = np.linalg.eigh(A); T = np.tril(A, -1); ip = lambda p, q: (p.conj()@q).real
        for x0 in (np.ones(K)+0j, W[:, 0], W[:, K//2], cplx(K)):
            r = 300; Y, V, X, As, a = acoder(A, eta, x0/nrm(x0), r); E = np.diff(V, axis=0, prepend=V[:1]); f = lambda x: ip(x, A@x)/2
            en = lambda k: As[k]*f(Y[k])+nrm(V[k])**2/2+eta*ip(T@E[k], V[k]); Z = .5; D = t = 0
            for k in range(1, r+1):
                pos = a[k]*f(X[k])+As[k-1]*f(Y[k-1]-X[k]); e = E[k]; de = e-E[k-1]; b = a[k]*A@X[k]
                assert nrm(e+eta*T@de+b) < 1e-9
                assert abs(en(k)-en(k-1)-(-nrm(e)**2/2+eta*f(e)+eta*ip(T@E[k-1], e)-pos)) < 1e-9
                assert 2*eta*f(V[k-1]) <= 8*pos+1e-12 and eta*(k+1)/2 <= a[k]+1e-12 <= eta*k+2e-12
                if k < r:
                    sg = eta*a[k]/(a[k]+a[k+1]); assert nrm(a[k+1]*A@X[k+1]-b-A@(eta*V[k]+eta*e-sg*Y[k])) < 1e-9
                D += nrm(e)**2+pos; t += nrm(de)**2; Z = max(Z, As[k]*f(Y[k])+nrm(V[k])**2/2)
                assert nrm(b)**2 <= 4*eta*Z+1e-12
                tr = max(tr, (t+nrm(e)**2)/(eta*(Z*L+D))); ratio = max(ratio, eta*k*k*f(Y[k]))
print(f"Theorem D: largest eta r^2 f / R^2 = {ratio:.3f}, constant in (D3) = {tr:.3f}")

# ---- Theorem E: a stationary cyclic method; pole at real lambda, and the scalar identity
K = 60; be, c = [.3, -.1], [.5, .9, -.3]; lam = .7; q = 1-sum(b*lam**(j+1) for j, b in enumerate(be)); cc = sum(x*lam**j for j, x in enumerate(c))
B0 = (.1*np.eye(K)+circ(K))/1.1; T = np.tril(B0, -1); ev = (nu(K, lam).real+.1*lam)/1.1; assert ev < 0
B = -(1-lam)*q/cc/ev*B0; T = np.tril(B, -1); U = B-T
assert abs(np.linalg.eigvals((1-lam)*q*np.eye(K)+cc*(T+lam*U))).min() < 1e-9
def stat(B, x0, r):
    K = len(B); d = [0*x0]*3; p = [0*x0]*3; x = x0.copy(); X = [x0]
    for _ in range(r):
        new = x.copy(); pn = 0*x0; dn = 0*x0
        for k in range(K):
            pn[k] = B[k]@new; dn[k] = be[0]*d[0][k]+be[1]*d[1][k]-c[0]*pn[k]-c[1]*p[0][k]-c[2]*p[1][k]; new[k] = x[k]+dn[k]
        x = new; d = [dn]+d[:2]; p = [pn]+p[:2]; X.append(x)
    return np.array(X)
X = stat(B, rng.normal(size=K), 120); assert nrm(X[-1]) > 1e3*nrm(X[0])*lam**-1    # unbounded
x = stat(np.array([[.5]]), np.ones(1), 300)[:, 0]; assert abs(np.sum(x*lam**np.arange(301))-1/((1-lam)+lam*.5*cc/q)) < 1e-9
# two cycles per step: the iteration with full maps, realized by idle cycles
B = (np.eye(40)+hilb(40))/2; x0 = rng.normal(size=40); x = x0.copy(); old = B@x0; S = 0*x0
for i in range(1, 201):
    p = np.array([B[k]@x for k in range(40)])          # idle cycle: x does not move
    x = x-.5*(2*p-old); old = p; S += x
    for u in (0*x0, rng.normal(size=40)): assert (B@u)@(S/i-u) <= nrm(u-x0)**2/i+1e-9
print("all checks passed")
