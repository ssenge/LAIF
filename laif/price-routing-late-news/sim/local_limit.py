"""How large may the step really be? Random layered networks, plain rule, m = 1: local stability of the equilibrium from the spectral radius of the delayed linear system."""
import sys
import numpy as np
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    from check_step import net

def flow(N, th, use):
    """use[l]: price vector used by the values of nodes, by hop distance. use(j) = prices of roads j hops ahead. Returns flow, value sum with use(0) everywhere if constant."""
    lay, ro, c, w = N
    h, F, Phi = len(lay) - 1, np.zeros(len(ro)), 0.0
    for b in range(lay[-1]):
        # V[j][l]: value at layer l computed j rounds ago
        V = [[None] * (h + 1) for _ in range(h + 1)]
        P = [None] * h
        for j in range(h, -1, -1):
            for l in range(h, -1, -1):
                if l == h:
                    V[j][l] = np.where(np.arange(lay[l]) == b, 0.0, np.inf); continue
                nxt = V[min(j + 1, h)][l + 1]
                if nxt is None: continue
                m = ro[:, 0] == l
                x = (c[m] + use(j)[m]).reshape(lay[l], lay[l + 1]) + nxt
                lo = x.min(1, keepdims=True); e = np.exp(-th * (x - lo))
                V[j][l] = lo[:, 0] - np.log(e.sum(1)) / th
                if j == 0: P[l] = e / e.sum(1, keepdims=True)
        f = w[b]; Phi += f @ V[0][0]
        for l in range(h):
            y = f[:, None] * P[l]; F[ro[:, 0] == l] += y.ravel(); f = y.sum(0)
    return F, Phi

r, out = np.random.default_rng(int(sys.argv[1])), []
for case in range(int(sys.argv[2])):
    h, n, th = int(r.integers(2, 7)), int(r.integers(2, 4)), 1.0
    N = net(r, h, n, 1); M, W = len(N[1]), N[3].sum()
    lam = r.uniform(.5, 3, M)  # any interior prices are an equilibrium for R = F(lam)
    J, eps = np.zeros((h, M, M)), 1e-5
    for j in range(h):  # J[j]: effect on the flow of a price as it was j rounds ago
        for a in range(M):
            d = np.zeros(M); d[a] = eps
            f = [flow(N, th, lambda i: lam + (s * d if i == j else 0))[0] for s in (1, -1)]
            J[j][:, a] = (f[0] - f[1]) / (2 * eps)
    def rad(g):
        A = np.zeros((h * M, h * M)); A[M:, :-M] = np.eye((h - 1) * M)
        A[:M] = g * np.hstack(list(J)); A[:M, :M] += np.eye(M)
        e = np.abs(np.linalg.eigvals(A)); return e.max()
    lo, hi = 1e-4 / (th * W), 100 / (th * W)
    for _ in range(30):  # largest step with all modes inside, up to neutral ones
        g = np.sqrt(lo * hi); lo, hi = (g, hi) if rad(g) < 1 + 1e-7 else (lo, g)
    out.append((h, lo * th * W, lo * th * W * h * h))
for h in range(2, 7):
    x = np.array([o[1:] for o in out if o[0] == h])
    if len(x): print(f"h={h} n={len(x)}: largest stable gam th W: min {x[:,0].min():.2f} median {np.median(x[:,0]):.2f} max {x[:,0].max():.2f}; times h^2: min {x[:,1].min():.1f}; example of Theorem 2: {8*np.sin(np.pi/2/h)**2:.2f}")
