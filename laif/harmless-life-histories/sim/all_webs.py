"""Two-year bound for all webs (all-webs.md): births of period N with all lag distributions free, against V.
The side condition E <= 1 is not imposed on the competitors, so the comparison is on the safe side.
Numerical maximization from finitely many starts, not a proof."""
import numpy as np
from scipy.optimize import minimize
def val(b, kP, kM, web):
    p, q, r, P, M = web; n, N = b.shape
    idx = (np.arange(N)[None]-np.arange(N)[:, None]) % N      # idx[l,t] = t-l
    B = b[:, idx]                                             # B[j,l,t] = b_j(t-l)
    C = M[:, :, None]*kM-P[:, :, None]*kP                     # signed total per lag
    L = np.einsum('ijl,jlt->it', C, B)
    S = p[:, None]*b*np.exp(np.minimum(q[:, None]*b-r[:, None]+L, 50)); F = (p[:, None]*b-S).sum()/N
    gb = p[:, None]-S*q[:, None]-p[:, None]*np.exp(np.minimum(q[:, None]*b-r[:, None]+L, 50))
    fut = (np.arange(N)[None]+np.arange(N)[:, None]) % N      # effect of b_j(t) at t+l
    gb = gb-np.einsum('ijl,ilt->jt', C, S[:, fut])
    G = -np.einsum('it,jlt->ijl', S, B)/N
    return F, gb/N, -P[:, :, None]*G, M[:, :, None]*G, S
def soft(z): e = np.exp(z-z.max(-1, keepdims=True)); return e/e.sum(-1, keepdims=True)
def pulse(web, rng, tries, N=2):
    n = len(web[0]); kP = np.zeros((n, n, N)); kM = kP.copy(); kP[..., 0] = 1; kM[..., 1 % N] = 1
    f = lambda v: (lambda o: (-o[0], -o[1].ravel()))(val(v.reshape(n, N), kP, kM, web)); best = (0, np.zeros((n, N)))
    for k in range(tries):
        x = rng.uniform(0, 4, (n, N))*(rng.random((n, N)) < rng.choice([.5, .75, 1]))
        if k % 4 == 0: x = np.repeat(rng.uniform(0, 3, (n, 1)), N, 1)*(1+.02*rng.normal(size=(n, N)))
        s = minimize(f, x.ravel(), jac=True, method='L-BFGS-B', bounds=[(0, 80)]*(n*N), options=dict(ftol=1e-15, gtol=1e-10, maxiter=2000))
        if -s.fun > best[0]: best = (-s.fun, s.x.reshape(n, N))
    return best
def compete(web, N, rng, kind, x=None):
    n = len(web[0]); m = n*n*N
    if kind == 0: b = rng.uniform(0, 4, (n, N))*(rng.random((n, N)) < rng.uniform(.3, 1))
    elif kind == 3: b = x[:, np.arange(N) % 2]*np.exp(.3*rng.normal(size=(n, N)))+.02*rng.random((n, N))    # near the best pulse, broken once if N is odd
    elif kind == 1: pat = rng.integers(0, 2, (n, 3)); b = pat[:, np.arange(N) % 3]*rng.uniform(.5, 4, (n, 1))+.01*rng.random((n, N))   # three-year patterns
    else: b = np.zeros((n, N)); b[np.arange(n), rng.integers(0, N, n)] = 1; b = (b if rng.random() < .5 else 1-b)*rng.uniform(.5, 4, (n, 1))
    z = rng.normal(size=2*m)*rng.choice([.3, 3])
    if kind == 3: K = np.zeros((2, n, n, N)); K[0, ..., 0::2] = 3; K[1, ..., 1::2] = 3; z = K.ravel()+.3*rng.normal(size=2*m)
    def f(v):
        b = v[:n*N].reshape(n, N); zP, zM = v[n*N:].reshape(2, n, n, N); a, c = soft(zP), soft(zM)
        F, gb, gP, gM, _ = val(b, a, c, web)
        t = lambda u, g: (u*(g-(u*g).sum(-1, keepdims=True))).ravel()
        return -F, -np.r_[gb.ravel(), t(a, gP), t(c, gM)]
    v0 = np.r_[b.ravel(), z]
    s = minimize(f, v0, jac=True, method='L-BFGS-B', bounds=[(0, 80)]*(n*N)+[(-20, 20)]*(2*m), options=dict(maxiter=400))
    return -s.fun, s.x[:n*N].reshape(n, N), f, v0
def rand_web(rng):
    n = int(rng.integers(1, 5)); q = rng.uniform(.5, 1.8, n)
    P = rng.uniform(.05, 1.2, (n, n))*(rng.random((n, n)) < .4); M = rng.uniform(.1, 2, (n, n))*(rng.random((n, n)) < .5)
    rho = max(abs(np.linalg.eigvals(P/q[:, None]))); P *= min(1, rng.uniform(.4, .9)/rho) if rho > 0 else 1
    return rng.uniform(.3, 3, n), q, rng.uniform(-.5, 4, n), P, M
def shares(x, web):
    p, q, r, P, M = web; return np.exp(q[:, None]*x-r[:, None]-P@x+M@x[:, ::-1])
if __name__ == '__main__':
    rng = np.random.default_rng(5); one = np.ones
    w = rand_web(rng); _, _, f, v0 = compete(w, 5, rng, 0); v0 = v0+.1; u = rng.normal(size=len(v0)); h = 1e-6
    a, g = (f(v0+h*u)[0]-f(v0-h*u)[0])/2/h, f(v0)[1]@u; assert abs(a-g) < 1e-5*(1+abs(a)), (a, g)      # gradient check
    each = np.ones((3, 3))-np.eye(3); Z = np.zeros((3, 3)); z1 = np.zeros((1, 1))
    named = [(f'three species, each burdened by both others, M = {m}', (one(3), one(3), 3*one(3), Z, m*each)) for m in (.3, .45, .55, .7)]+[
             ('one species, own burden 4', (one(1), one(1), 4*one(1), z1, z1+4)),
             ('prey burdened by predator and own cohorts', (one(2), np.array([1.4, 1.]), np.array([3., 4.]), np.array([[0, .4], [0, 0]]), np.array([[0, 0], [1., .8]])))]
    for nm, web in named:
        V, x = pulse(web, rng, 40); Y, c = pulse(web, rng, 10, 1); assert shares(c, web)[c > 1e-6].max() <= 1
        A = {N: max(compete(web, N, rng, k % 4, x)[0] for k in range(24)) for N in (3, 4, 5, 6)}
        E = shares(x, web)[x > 1e-6]; print(f'{nm}: constant {Y:.4f}, V {V:.4f}, largest share {E.max():.3f}, period N', {N: round(float(a), 4) for N, a in A.items()}, 'pulse', x.round(3).tolist(), flush=True)
        assert max(A.values()) <= V+1e-8*(1+V) and E.max() <= 1
    gap = []
    for _ in range(120):
        web = rand_web(rng); N = int(rng.integers(2, 9)); V, x = pulse(web, rng, 16)
        s = max(compete(web, N, rng, k % 4, x)[0] for k in range(6))
        if s > V+1e-8*(1+V): V = max(V, pulse(web, rng, 200)[0])                                         # V was a local maximum: search again
        assert s <= V+1e-8*(1+V), (web, N, s, V)
        gap.append((V-s)/(1+V))
    print(len(gap), 'random webs, no value above V; within 1e-5 of V:', sum(g < 1e-5 for g in gap))
