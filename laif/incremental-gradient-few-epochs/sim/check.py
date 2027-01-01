"""Checks of proofs/PROOFS.md, Lemmas 1, 2 and Theorem 2, on finite families (not a proof)."""
import numpy as np
rng = np.random.default_rng(0)
PI2 = np.pi**2

def instance(kind, n, d, L):            # mu = 1, x* = 0, f_i(x) = q_i(x) + <g_i, x>
    U = np.zeros((n, d))
    if kind == "rot":                   # instance of Theorem 3.3 in the source, L' = L/2
        t = 2*np.pi*np.arange(n)/n
        U[:, 0], U[:, 1] = -np.sin(t), np.cos(t)
        g = np.zeros((n, d)); g[:, 0], g[:, 1] = -np.cos(t), -np.sin(t)
        return U, np.full(n, L/2-1), g
    if kind == "flat":                  # all Hessians nearly flat in direction 0
        U[:, 1:] = rng.normal(size=(n, d-1)); U /= np.linalg.norm(U, axis=1)[:, None]
        U[:, 0] = 1/np.sqrt(L)
    else:
        U = rng.normal(size=(n, d))
    U /= np.linalg.norm(U, axis=1)[:, None]
    g = np.sign(np.arange(n)-n/2+.5)[:, None]*rng.normal(size=d)
    if kind != "flat": g = np.cumsum(rng.normal(size=(n, d)), 0)
    else: g = -U*np.sign(np.arange(n)-n/2+.5)[:, None]
    g = g-g.mean(0); g /= np.linalg.norm(g, axis=1).max()
    return U, np.full(n, L-1), g

def run(U, a, g, eta, x, epochs, hinge, perm=False):
    """f_i = |x|^2/2 + a_i phi(<u_i,x>) + <g_i,x>, phi = t^2/2 or max(t,0)^2/2 (nonlinear gradient)."""
    n = len(a); w = (lambda t: np.maximum(t, 0)) if hinge else (lambda t: t)
    F = lambda x: x@x/2 + np.mean(a*w(U@x)**2)/2
    starts = [F(x)]
    for _ in range(epochs):
        D = 0; cyc = []
        for i in (rng.permutation(n) if perm else range(n)):
            t = w(U[i]@x); D += x@x/2 + a[i]*t*t/2
            cyc.append(F(x)); x = x-eta*(x+a[i]*t*U[i]+g[i])
        starts.append(F(x))
    return x, D/n, max(cyc), np.array(starts)

r1 = r2 = 0; checks = 0
for kind in ("rot", "flat", "rand"):
    for L in (30., 100.):
        for n in (20, 50):
            for s in (.5, 2., 5., 15.):
                S = s/L; eta = S/n
                if eta*L > 1: continue
                for hinge in (False, True):
                    U, a, g = instance(kind, n, 2 if kind == "rot" else 8, L)
                    K = int(np.ceil(14/S))  # enough to sit on the periodic orbit
                    z, Dbar, E, _ = run(U, a, g, eta, np.zeros(U.shape[1]), K, hinge)
                    b1, b2 = L*S*S/2, L*S*S*(1+(1+s)**2/4)
                    assert Dbar <= b1*(1+1e-6) and E <= b2*(1+1e-6) and z@z <= 1+1e-6
                    r1, r2 = max(r1, Dbar/b1), max(r2, E/b2); checks += 1
                    # Theorem 2: new order in every epoch, second half averaged
                    K = 2*int(np.ceil(1/S)); x0 = 3*np.ones(U.shape[1]); lam = S*K
                    _, _, _, st = run(U, a, g, eta, x0, K, hinge, True)
                    R = np.exp(-lam/2)*(x0@x0)+L*S*S
                    assert st[K//2:K].mean() <= (2+4*s*s)*(2*R/(S*K)+L*S*S/2)+L*S*S/2
print("orbit checks", checks, "largest ratio to bound: Bregman %.3f, gap %.3f" % (r1, r2))

# Lemma 2: closed form of the rotating orbit and its lower bound
for L in (30., 1e3, 1e5):
    for n in (80, 300, 1000):
        for s in np.geomspace(8*PI2/n, 2*n, 25):
            S = s/L; eta = S/n; d = 2*np.pi/n; c = 1-np.cos(d); l = L/2
            M = np.array([[eta-c, -np.sin(d)], [np.sin(d), eta*l-c]])
            x = np.linalg.solve(M, [eta, 0.])
            assert np.linalg.norm(x) >= S*S*l/(2*(S*S*l+4*PI2))*(1-1e-9)
L, n, s = 300., 150, 5.; eta = s/L/n; d = 2*np.pi/n; c = 1-np.cos(d)
U, a, g = instance("rot", n, 2, L)
z, *_ = run(U, a, g, eta, np.zeros(2), 1200, False)
M = np.array([[eta-c, -np.sin(d)], [np.sin(d), eta*L/2-c]])
assert abs(np.linalg.norm(z)-np.linalg.norm(np.linalg.solve(M, [eta, 0.]))) < 1e-6
print("rotating orbit ok")
