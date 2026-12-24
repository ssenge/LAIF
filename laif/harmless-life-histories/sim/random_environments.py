"""Culling in random environments (random-environments.md): numerical checks of the bound of Theorem 1, of Theorems 2 to 5,
of Corollaries 1, 2 and 4, and the table of Section 6. Fixed seeds, one core. Not proofs."""
import numpy as np
from scipy.optimize import minimize, linprog
from scipy.special import lambertw
rng = np.random.default_rng(1)
g = lambda a, q: np.real(lambertw(q*a))/q          # b e^{qb} = a

def phi(x, m, q, r, p, P, M):
    """x, m: (n,2). Two-year function (3) and gradient; the noise m enters r."""
    E = np.exp(q[:, None]*x - r[:, None] - m - P@x + M@x[:, ::-1])
    S = p[:, None]*x*E
    G = p[:, None]*(1-E*(1+q[:, None]*x)) + P.T@S - (M.T@S)[:, ::-1]
    return .5*(p@(x*(1-E))).sum(), .5*G

def vmax(m, q, r, p, P, M, starts=12, rg=None):
    rg = rg or np.random.default_rng(0)
    n = len(q); best = (0, np.zeros((n, 2)))
    for k in range(starts):
        x0 = rg.random((n, 2))*rg.choice([.3, 1.5, 4])*(rg.random((n, 2)) < .8)
        f = lambda v: tuple(-np.asarray(u).ravel() if i else -u for i, u in enumerate(phi(v.reshape(n, 2), m, q, r, p, P, M)))
        s = minimize(f, x0.ravel(), jac=True, bounds=[(0, 60)]*(2*n), method="L-BFGS-B", options=dict(ftol=1e-13, gtol=1e-9))
        if -s.fun > best[0]: best = (-s.fun, s.x.reshape(n, 2))
    return best

def web(n):
    q = rng.uniform(.6, 1.6, n); r = rng.uniform(.5, 3, n); p = rng.uniform(.5, 2, n)
    P = rng.random((n, n))*(rng.random((n, n)) < .5); M = 1.6*rng.random((n, n))*(rng.random((n, n)) < .6)
    rho = max(abs(np.linalg.eigvals(P/q[:, None])))
    if rho > .6: P *= .6/rho
    return q, r, p, P, M

# 1. Theorem 1: births optimized with full knowledge of a periodic noise, against the bound with paired quantiles
def path_yield(b, xi, q, r, p, P, M, kP, kM):
    n, N = b.shape
    F = np.fft.fft; L = lambda k, y: np.real(np.fft.ifft(F(k)*F(y)))
    Lam = np.zeros((n, N))
    for i in range(n):
        for j in range(n):
            Lam[i] += M[i, j]*L(kM[i, j], b[j]) - P[i, j]*L(kP[i, j], b[j])
    S = p[:, None]*b*np.exp(q[:, None]*b - r[:, None] - xi + Lam)
    G = p[:, None] - S*(1/np.maximum(b, 1e-300)+q[:, None])
    for j in range(n):
        for i in range(n):
            c = lambda k, y: np.real(np.fft.ifft(np.conj(F(k))*F(y)))
            G[j] += P[i, j]*c(kP[i, j], S[i]) - M[i, j]*c(kM[i, j], S[i])
    return (p@b-S.sum(0)).mean(), G/N

def kernels(n, N):
    k = np.zeros((n, n, N)); w = rng.dirichlet(np.ones(4)*.3, (n, n)); k[:, :, 1:5] = w; return k

def paired(xi, w):
    s = np.sort(xi, axis=1); N = s.shape[1]
    # pairs (k, N-1-k); each value of vmax is an average over two years
    vals = [vmax(np.stack([s[:, k], s[:, N-1-k]], 1), *w, starts=10)[0] for k in range(N//2)]
    return np.mean(vals)

def test1():
    worst = -9; best_gap = 9
    for _ in range(25):
        n = rng.integers(1, 4); N = 6; w = web(n); xi = rng.normal(0, .8, (n, N)).clip(-2, 2)
        B = paired(xi, w); J = 0
        for k in range(4):
            kP, kM = kernels(n, N), kernels(n, N)
            for s in range(3):
                b0 = rng.random((n, N))*3+1e-6
                f = lambda v: tuple(-np.asarray(u).ravel() if i else -u for i, u in enumerate(path_yield(v.reshape(n, N), xi, *w, kP, kM)))
                J = max(J, -minimize(f, b0.ravel(), jac=True, bounds=[(1e-9, 40)]*(n*N), method="L-BFGS-B").fun)
        worst = max(worst, J-B); best_gap = min(best_gap, (B-J)/B)
    assert worst < 1e-6, worst
    # an alternating noise for which the bound is attained is in test7
    print("1. paired bound: max(J-bound) = %.2e, smallest relative gap %.4f" % (worst, best_gap))

# 2. Theorem 2: V2 is convex in the growth rates
def test2():
    w0 = 9
    for _ in range(60):
        n = rng.integers(1, 4); w = web(n); a, b = rng.normal(0, .8, (2, n, 2))
        w0 = min(w0, .5*vmax(a, *w)[0]+.5*vmax(b, *w)[0]-vmax((a+b)/2, *w)[0])
    assert w0 > -1e-7, w0
    print("2. convexity: smallest midpoint defect %.2e" % w0)

def best_constant(q, r, p, P, M):
    n = len(q); Mh = np.diag(q)-P+M; b = (0, None)
    def f(x):
        E = np.exp(Mh@x-r); S = p*x*E
        return -(p@x-S.sum()), -(p*(1-E)-Mh.T@S)
    for _ in range(12):
        s = minimize(f, rng.random(n)*2, jac=True, bounds=[(0, 50)]*n, method="L-BFGS-B", options=dict(ftol=1e-15, gtol=1e-11))
        if -s.fun > b[0]: b = (-s.fun, s.x)
    return b

# 3. Theorems 3, 4, 5: fixed numbers, fixed shares, quadratic upper bound
def test3():
    done = 0; mind = 9; errN = errS = 0; ratio = 0
    while done < 12:
        n = rng.integers(1, 4); q, r, p, P, M = web(n); P *= .4; M *= .4
        Y, x = best_constant(q, r, p, P, M)
        if x is None or x.min() < .05: continue
        E = np.exp((np.diag(q)-P+M)@x-r); H = np.diag(q)-P-M; W = np.diag(p*E)
        sy = (W@H+H.T@W)/2
        if E.max() > .8 or np.linalg.eigvalsh(sy)[0] < .02: continue
        N = 40000; A = np.linalg.cholesky(np.eye(n)*.6+.4)
        e = (A@rng.normal(size=(n, N+8))).clip(-2.5, 2.5)
        xi = .15*(e+rng.uniform(-1, 1)*np.roll(e, 1, 1)); xi -= xi.mean(1, keepdims=True)
        lP, lM = rng.integers(1, 3, (2, n, n)); J = np.arange(n)
        s = x*E; bb = {}
        for mode in "NS":
            b = np.tile(x[:, None], (1, N+8)).astype(float); ok = True
            for t in range(8, N+8):
                L = (M*b[J[None, :], t-lM]).sum(1)-(P*b[J[None, :], t-lP]).sum(1)
                st = s if mode == "N" else E*b[:, t-3]
                ok &= (st <= b[:, t-3]).all()
                b[:, t] = g(st*np.exp(r+xi[:, t]-L), q)
            assert ok or mode == "N"
            if not ok: break
            z = b[:, 8:]/x[:, None]; bb[mode] = z
        if len(bb) < 2: continue
        gN = p@(bb["N"].mean(1)*x-s)-Y; gS = p@(bb["S"].mean(1)*x*(1-E))-Y
        pred = (p*s)@((bb["N"]-1-np.log(bb["N"])).mean(1)+xi[:, 8:].mean(1))
        sig = xi.std(1); up = .25*(p*E*sig)@np.linalg.solve(sy, p*E*sig)
        errN = max(errN, abs(gN-pred)); errS = max(errS, abs(gS)); mind = min(mind, gN); ratio = max(ratio, gN/up)
        done += 1
    assert errN < 1e-5 and errS < 1e-4 and mind > 0 and ratio <= 1
    print("3. identity error (numbers) %.1e, shares minus Y* %.1e, smallest gain of fixed numbers %.2e, gain/upper bound <= %.3f" % (errN, errS, mind, ratio))

# 4. Dynamic programming, one species, burden Mb at lag 1, iid two-point noise. The limit s <= b(t-2) is dropped.
def dp(qb, r, Mb, xi, pr, mode, K=241):
    top = max(r+max(xi), .5)/qb; u = np.linspace(0, top, K); h = np.zeros(K); lo = hi = 0
    if mode == "II":
        R = [u[None, :]*(1-np.exp(qb*u[None, :]+Mb*u[:, None]-r-e)) for e in xi]
        step = lambda h: sum(w*(Rk+h[None, :]).max(1) for w, Rk in zip(pr, R))
    else:
        s = np.concatenate([[0], np.geomspace(1e-4, top, 500)])
        B = [g(s[None, :]*np.exp(r+e-Mb*u[:, None]), qb) for e in xi]
        step = lambda h: sum(w*(Bk+np.interp(Bk, u, h)) for w, Bk in zip(pr, B)).__sub__(s[None, :]).max(1)
    for _ in range(3000):
        hn = .5*(step(h)+h); d = hn-h; h = hn-hn[0]           # lazy iteration, avoids period 2
        if np.ptp(d) < 1e-8: break
    return 2*d.mean()

def test4():
    print("4. q=p=1, r=2, iid noise +-a (prob. 1/2). norm: mean 0 or E e^xi = 1")
    print("   M    a   norm   V       I(dp)   II(dp)  bound_I  bound_II")
    for Mb in (0., .6, 1., 2.):
        for a in (.3, 1.):
            for norm in ("mean", "exp"):
                xi = np.array([-a, a])-(np.log(np.cosh(a)) if norm == "exp" else 0)
                w = lambda r: (np.ones(1), np.array([r]), np.ones(1), np.zeros((1, 1)), np.array([[Mb]]))
                V = vmax(np.zeros((1, 2)), *w(2.))[0]
                bI = vmax(np.zeros((1, 2)), *w(2.+np.log(np.exp(xi).mean())))[0]; bII = vmax(xi[None, :], *w(2.))[0]
                j1, j2 = dp(1., 2., Mb, xi, (.5, .5), "I"), dp(1., 2., Mb, xi, (.5, .5), "II")
                print("  %.1f  %.1f  %-5s %.4f  %.4f  %.4f  %.4f   %.4f" % (Mb, a, norm, V, j1, j2, bI, bII))
                assert j1 <= bI+2e-4 and j2 <= bII+2e-4 and j1 <= j2+2e-4

# 5. Tie M = q: constant numbers against rotation (every second year class) under iid noise
def test5():
    r = 2.; x = minimize(lambda v: -v[0]*(1-np.exp(2*v[0]-r)), [.4]).x[0]; E = np.exp(2*x-r)
    N = 400000; a = .3; xi = np.where(rng.random(N) < .5, a, -a)
    for Mb in (1., 1.01):
        b = x; tot = 0; s = x*E; mn = 9; seq = np.empty(N)
        lam = np.exp(r+xi)*s
        for t in range(N):
            # Newton for b e^{b} = lam e^{-M b_old}
            k = np.log(lam[t])-Mb*b; y = b
            for _ in range(5): y = max(y-(np.log(y)+y-k)/(1/y+1), 1e-6)
            b = y; seq[t] = b
        const = seq[100:].mean()-s; assert seq.min() > s
        rot = max(.5*(g(S*np.exp(r+np.array([a, -a])), 1.).mean()-S) for S in np.linspace(.5*2*s, 1.5*2*s, 4001))
        det = (x*(1-E) if Mb == 1 else max(v*(1-np.exp((1+Mb)*v-r)) for v in np.linspace(.2, .8, 60001)))
        V = 1*vmax(np.zeros((1, 2)), np.ones(1), np.array([r]), np.ones(1), np.zeros((1, 1)), np.array([[Mb]]))[0]
        print("5. M=%.2f: no noise constant %.5f rotation %.5f; noise: constant numbers %.5f, best rotation %.5f" % (Mb, det, V, const, rot))
        assert const > rot and V >= det-1e-8

# 6. One species, no links: second-order constants and the sign change at q x = sqrt2 - 1 for E e^xi = 1
def test6():
    v = lambda r: (lambda b: b*b/(1+b))(np.real(lambertw(np.exp(r+1)))-1)     # (1+b)e^b = e^r, q=1
    for b in (.3, .5):
        r = b+np.log(1+b); a = .1; m = np.log(np.cosh(a)); d = (v(r+a-m)+v(r-a-m))/2-v(r)
        assert (d > 0) == (b < 2**.5-1)
        d0 = (v(r+a)+v(r-a))/2-v(r); assert abs(d0/(a*a/2/((1+b)*(2+b)))-1) < .02 and d0 <= a*a/4/(1+b)
        S = b/(1+b); dI = max((g(s*np.exp(r+a), 1)+g(s*np.exp(r-a), 1))/2-s for s in np.linspace(.8*S, 1.2*S, 20001))-v(r)
        assert abs(dI/(S*a*a/2/(1+b)**2)-1) < .02
    print("6. one-species constants and sign change confirmed")

# 7. V fails (Corollary 1): q=p=1, r=2, burden 0.6 at lag 1, breeding age 2, noise a-m, -a-m in turn, E e^xi = 1; run the model itself
def test7():
    a, r, Mb = .5, 2., .6; m = np.log(np.cosh(a)); xi = np.array([a, -a])-m; o = np.ones(1)
    v, x = vmax(xi[None, :], o, np.array([r]), o, np.zeros((1, 1)), np.array([[Mb]])); x = x[0]
    V = vmax(np.zeros((1, 2)), o, np.array([r]), o, np.zeros((1, 1)), np.array([[Mb]]))[0]
    E = x*0; b = list(x); y = 0
    for i in (0, 1): E[i] = np.exp(x[i]-r-xi[i]+Mb*x[1-i])
    for t in range(2, 42):
        s = E[t % 2]*b[t-2]; y += b[t-2]-s; b.append(g(s*np.exp(r+xi[t % 2]-Mb*b[t-1]), 1.))
    assert E.max() < 1 and abs(y/40-v) < 1e-6 and v > V+.02
    def share(E, a):                                                   # average yield under one constant share
        e = np.array([a, -a])-np.log(np.cosh(a)); b = [1., 1.]; y = 0
        for t in range(2, 1002):
            if t >= 602: y += b[t-2]*(1-E)
            b.append(g(E*b[t-2]*np.exp(r+e[t % 2]-Mb*b[t-1]), 1.))
        return y/400
    top = max(share(E, 1.) for E in np.linspace(.35, .42, 141)); assert abs(top-.4956) < 1e-4 and abs(share(.3835, 1.)-top) < 1e-5
    top = max(share(E, .5) for E in np.linspace(.3, .6, 301)); assert abs(top-.4391) < 1e-4
    print("7. fair alternating noise: births", x.round(4), "shares", E.round(4), "yield %.5f > V = %.5f" % (v, V))

# 8. Corollary 4 for random pairs of species: second-order constant of the paired bound
def test8():
    done = 0; err = 0
    while done < 6:
        q, r, p, P, M = web(2); P *= .4; M *= .4
        Y, x = best_constant(q, r, p, P, M)
        if x is None or x.min() < .3: continue
        V, xx = vmax(np.zeros((2, 2)), q, r, p, P, M)
        if V > Y+1e-9: continue
        S = np.diag(p*x*np.exp((np.diag(q)-P+M)@x-r)); z = rng.normal(size=(2, 2)); e = .02; tot = 0
        for sg, zz in ((1, (z[:, 0]+z[:, 1])/2), (-1, (z[:, 0]-z[:, 1])/2)):
            J = np.diag(1/x)+np.diag(q)-P+sg*M
            R = S@J@np.linalg.solve(J.T@S@J-S@np.diag(x**-2.), J.T@S)-S; tot += zz@R@zz
            assert np.linalg.eigvalsh((R+R.T)/2)[0] > -1e-9
        a = vmax(e*z, q, r, p, P, M)[0]+vmax(-e*z, q, r, p, P, M)[0]-2*V
        err = max(err, abs(a/(e*e*tot)-1)); done += 1
    assert err < .02, err
    print("8. second-order constant: largest relative error %.1e" % err)

if __name__ == "__main__":
    import sys
    for k in (sys.argv[1:] or "12345678"): globals()["test"+k]()
