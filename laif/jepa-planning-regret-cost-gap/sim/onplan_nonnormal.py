"""Coupled (non-normal) linear world z' = A z + B u, model A + eps*Dl. Exact mean regret of the open-loop planner
vs E|e|^2, e = model error of the trajectory under the planner's own optimal actions. z0, g ~ N(0, I)."""
import numpy as np
rng = np.random.default_rng(1)
n, m, P, lam = 6, 2, 12, 0.3
def blocks(A, B):
    Phi = np.vstack([np.linalg.matrix_power(A, t) for t in range(1, P + 1)])
    G = np.zeros((n * P, m * P))
    for t in range(P):
        for k in range(t + 1):
            G[n*t:n*t+n, m*k:m*k+m] = np.linalg.matrix_power(A, t - k) @ B
    return Phi, G
def gains(Phi, G):   # u = -K (Phi z0 - S g), S stacks identities
    K = np.linalg.solve(G.T @ G + lam * np.eye(m * P), G.T); return K
S = np.vstack([np.eye(n)] * P)
ratios = []
for trial in range(200):
    nonnorm = rng.uniform(0, 3)
    A = np.diag(rng.uniform(0.3, 0.98, n)) + nonnorm * np.triu(rng.normal(0, 0.3, (n, n)), 1)
    A *= 0.98 / max(1, max(abs(np.linalg.eigvals(A))))
    B = rng.normal(0, 1, (n, m))
    Ah = A + 1e-4 * rng.normal(0, 1, (n, n))
    Phi, G = blocks(A, B); Phih, Gh = blocks(Ah, B)
    K, Kh = gains(Phi, G), gains(Phih, Gh)
    def cost(U0, Ug):   # u = U0 z0 + Ug g; E of |Phi z0 + G u - S g|^2 + lam|u|^2
        c0 = Phi + G @ U0; cg = G @ Ug - S
        return np.sum(c0**2) + np.sum(cg**2) + lam * (np.sum(U0**2) + np.sum(Ug**2))
    R = cost(-Kh @ Phih, Kh @ S) - cost(-K @ Phi, K @ S)
    e0 = (Phih - Phi) - (Gh - G) @ K @ Phi; eg = (Gh - G) @ K @ S
    E = np.sum(e0**2) + np.sum(eg**2)
    ratios.append(R / E)
    # Theorem: grad of the cost gap at u* is 2(Gh^T e + (Gh - G)^T r*); Hessians 2(G^T G + lam I), 2(Gh^T Gh + lam I)
    r0 = Phi - G @ K @ Phi; rg = G @ K @ S - S
    d2 = np.sum((2 * (Gh.T @ e0 + (Gh - G).T @ r0))**2) + np.sum((2 * (Gh.T @ eg + (Gh - G).T @ rg))**2)
    s, sh = np.linalg.svd(G, compute_uv=False), np.linalg.svd(Gh, compute_uv=False)
    mu, L = 2 * (lam + s.min()**2 * (len(s) == m * P)), 2 * (lam + s.max()**2)
    muh, Lh = 2 * (lam + sh.min()**2 * (len(sh) == m * P)), 2 * (lam + sh.max()**2)
    assert mu / (2 * Lh**2) * d2 * (1 - 1e-6) <= R <= L / (2 * muh**2) * d2 * (1 + 1e-6)
r = np.array(ratios); print('regret / on-plan error: %.3g..%.3g (spread %.2f)' % (r.min(), r.max(), r.max() / r.min()))
assert r.max() / r.min() < 5  # ratio can pass 1 when the optimal residual r* is nonzero (underactuated)
