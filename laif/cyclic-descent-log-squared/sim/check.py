"""Numerical checks for the statements in PROOFS.md (every assert is an inequality used or claimed there)."""
import numpy as np
from math import ceil, log, log2, pi, sqrt, exp
rng = np.random.default_rng(0)

def circ(K, low, eps):
    t = K//4; l = np.arange(K); l = np.where(l > K/2, l-K, l)
    a = np.where(abs(l) < t, 1.0, low); a[abs(l) == t] = eps
    c = np.fft.ifft(a).real
    A = c[(np.arange(K)[:, None]-np.arange(K)) % K]
    v = np.exp(2j*pi*t*np.arange(K)/K)/sqrt(K)
    return A, np.tril(A, -1), v

# 1. Lemma 1 (chaining) and Theorem 1 on non-quadratic functions: sum_i hub(<c_i,x>-b_i), |C|=1, and piecewise/LSE variants
def cycle(grad, x):
    x = x.copy(); g0 = grad(x)
    for k in range(len(x)): x[k] -= grad(x)[k]
    return x, g0
worst = 0
for trial in range(300):
    K = int(rng.integers(2, 40)); n = int(rng.integers(1, 60))
    C = rng.normal(size=(n, K)) if trial % 2 else np.tril(np.ones((n, K)))+.1*rng.normal(size=(n, K))
    C /= np.linalg.norm(C, 2); b = rng.normal(size=n)*rng.choice([.1, 1, 5])
    kind = trial % 3
    phi = [lambda s: np.clip(s, -.3, .3), lambda s: np.maximum(s, 0), lambda s: np.tanh(s)][kind]
    grad = lambda x: C.T@phi(C@x-b)
    x = rng.normal(size=K)*rng.choice([.1, 1, 10])
    for _ in range(5):
        y, g0 = cycle(grad, x); d = np.linalg.norm(y-x)
        if d > 1e-9: worst = max(worst, np.linalg.norm(g0)/d/(1+ceil(log2(K))))
        x = y
assert worst <= 1+1e-9
print("Lemma 1: max |grad|/((1+m)|d|) =", round(worst, 3))

# 2. Theorem 2: j, the slow eigenvalue, the decay, and a real run
for K in (64, 65, 127, 256, 600):
    m = ceil(log2(K))
    for eps in (1/30000, 1e-6):
        A, T, v = circ(K, .5, eps)
        vTv = np.vdot(v, T@v); j = abs(vTv.imag)
        assert abs(np.vdot(v.conj(), T@v)) < 1e-12
        assert abs(vTv.real-(eps-A[0, 0])/2) < 1e-12
        assert j >= (log((K-5)/2)-1)/(4*pi)-1e-12 and j >= log(K)/(8*pi)
        assert np.linalg.norm(T, 2) <= m and m <= 1.7*log(K)
        lam, H = np.linalg.eig(np.linalg.solve(np.eye(K)+T, A))
        i = np.argmin(abs(lam)); assert abs(lam[i]) <= 2*eps/j and abs(lam[i].imag) > 0
        rate = 1-abs(1-lam[i])**2; assert rate <= 8*eps/j**2*(1+1e-6)
    r = int(j*j*30000/16)+2000; eps = min(1/30000, j*j/16/r)
    A, T, v = circ(K, .5, eps); M = np.eye(K)-np.linalg.solve(np.eye(K)+T, A)
    lam, H = np.linalg.eig(M); h = H[:, np.argmin(abs(1-lam))]
    f = lambda x: x@A@x/2
    best = 0
    for x0 in (h.real, h.imag):
        # one true coordinate cycle equals M
        x = x0.copy()
        for k in range(K): x[k] -= A[k]@x
        assert np.allclose(x, M@x0)
        best = max(best, f(np.linalg.matrix_power(M, r)@x0)/(2*f(x0)/eps))
    assert best >= min(1/30000, j*j/16/r)/8
    print(f"Thm 2: K={K} j={j:.3f} r={r} f(x_r) r/(R0^2)={best*r:.5f}")

# 3. log^2 growth of sup_eps r f(x_r)/R0^2 as r->inf: |w0|^2/(4 e s) per the slow mode
for K in (2**6, 2**8, 2**10):
    A, T, v = circ(K, 0.02, 0); w = 1+np.vdot(v, T@v)
    print(f"limit constant K={K}: {abs(w)**2/(4*exp(1)*w.real):.4f}  j={abs(w.imag):.3f}")

# 4. Theorem 4 (quadratics, start distance): f(x_r) <= 1.78 (1+m)^3 |x0|^2/r, and the numerical range inequality
for K in (8, 64, 200):
    m = ceil(log2(K))
    for eps in (.3, 1e-2, 1e-3, 0):
        A, T, v = circ(K, .5*rng.random(), eps)
        lam, U = np.linalg.eigh(A); B = (U*np.sqrt(np.maximum(lam, 0)))@U.T
        G = B@np.linalg.solve(np.eye(K)+T, B); N = np.eye(K)-G
        for _ in range(50):
            w = rng.normal(size=K)+1j*rng.normal(size=K); w /= np.linalg.norm(w)
            g = np.vdot(w, G@w); assert 1-abs(1-g)**2 >= abs(g)/(1+m)-1e-12
        for r in (1, 10, 100, 1000, 10000):
            NB = np.linalg.norm(np.linalg.matrix_power(N, r)@B, 2)**2/2
            assert NB*r <= 1.78*(1+m)**3

# 5. Theorem 5: averaging (K=128, smooth test psi) and the planar flow with psi
K = 128; A, T, v = circ(K, .05, 0); E = np.vstack([v.real, v.imag])*sqrt(2)
S = E@(np.eye(K)+T)@E.T; s, j = S[0, 0], S[1, 0]
assert np.allclose(S, [[s, -j], [j, s]])
gpsi = lambda p: np.array([np.tanh(p[0]), p[1]/sqrt(1+p[1]**2)])
errs = []
for r in (200, 400, 800):
    lamb = 2/r; x = E.T@np.array([1., .5]); AA = A
    for _ in range(r):
        for k in range(K): x[k] -= AA[k]@x+lamb*(E[:, k]@gpsi(E@x))
    p = np.array([1., .5]); h = 2/20000
    for _ in range(20000): p = p-h*np.linalg.solve(S, gpsi(p))
    errs.append(np.linalg.norm(E@x-p))
print("averaging errors", errs); assert errs[2] < errs[1] < errs[0] and errs[2] < .3*errs[0]

for j in (30., 120.):
    s = .75; q = sqrt(j/13); TT = exp(q)-1; eta = 100.
    rr = np.expm1(np.linspace(0, q, 4000)); mm = 1-np.log1p(rr)/q; W = 1+rr-np.log1p(rr)
    V = np.vstack([np.zeros(2), np.c_[-mm, np.ones_like(mm)]/W[:, None], np.zeros(2)]); P0, D = V[:-1], np.diff(V, axis=0)
    DD = (D**2).sum(1)
    def prox(p):                       # grad psi = projection of eta*p on conv{0, G_r}
        u = eta*p; c = np.clip(((u-P0)*D).sum(1)/DD, 0, 1); Z = P0+c[:, None]*D
        g = Z[np.argmin(((u-Z)**2).sum(1))]; return g, g@p-g@g/(2*eta)
    Si = np.linalg.inv(np.array([[s, j], [-j, s]])); p = np.array([0., 1.]); tau = j*q*TT/sqrt(2); t = 0
    while t < tau:
        g, val = prox(p); assert val >= .7 and -g[1]-1e-9 <= g[0] <= 1e-9
        assert g[1] <= 1/(1+p[0]/q-np.log1p(p[0]/q))+1e-3
        h = min(.02*(1+p[0]/q)*j/40, tau-t)+1e-12; p = p-h*Si@g; t += h
    print(f"planar flow j={j}: tau={tau:.0f} psi(tau)={val:.3f} a={p[0]:.1f} <= {q*TT:.1f}"); assert val >= .7 and p[0] <= q*TT
print("all checks passed")
