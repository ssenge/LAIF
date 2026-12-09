"""Diagonal linear world, per mode z' = rho z + u + w. Open-loop planner over horizon P minimizes
sum_t (z_t - g)^2 + lam u_t^2 with its model rho_hat; regret = true cost of its plan minus optimal true cost,
averaged over z0, g ~ N(0, v). Shared definitions for weights.py and onplan.py."""
import numpy as np
rng = np.random.default_rng(0)
D, P, lam = 32, 12, 0.3
rho = np.sort(rng.uniform(0.3, 0.99, D)); v = rng.uniform(0.2, 2.0, D)

def mats(r, T):
    a = r ** np.arange(1, T + 1)
    G = np.array([[r ** (t - k) if k <= t else 0.0 for k in range(T)] for t in range(T)])
    return a, G

def regret(r, rh):
    """exact mean regret for z0, g ~ N(0, v): plan u = K0 z0 + Kg g is linear, cost quadratic."""
    a, G = mats(r, P); ah, Gh = mats(rh, P); one = np.ones(P)
    M = np.linalg.solve(Gh.T @ Gh + lam * np.eye(P), Gh.T)
    def cost(K0, Kg):   # E over z0, g of |a z0 + G(K0 z0 + Kg g) - g 1|^2 + lam |K0 z0 + Kg g|^2, times 1/v
        c0 = a + G @ K0; cg = G @ Kg - one
        return c0 @ c0 + cg @ cg + lam * (K0 @ K0 + Kg @ Kg)
    Mt = np.linalg.solve(G.T @ G + lam * np.eye(P), G.T)
    return cost(-M @ ah, M @ one) - cost(-Mt @ a, Mt @ one)

def hstep(r, rh, vv, H):   # mean over s = 1..H of squared rollout error under random unit actions, stationary z0
    e = 0.0
    for s in range(1, H + 1):
        e += vv * (r ** s - rh ** s) ** 2 + sum((r ** k - rh ** k) ** 2 for k in range(s))
    return e / H
