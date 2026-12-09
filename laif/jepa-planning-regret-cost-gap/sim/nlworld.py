"""Nonlinear latent world z' = A z + B u + beta sin(Q z), z in R^4, u in R^2. Model: z' = Am z + Bm u + Th tanh(R z + b)
(fixed random features, ridge fit, misspecified). Open-loop planner over P steps: min sum_t |z_t - g|^2 + lam |u|^2.
Regret on held-out tasks (z0, g) = true cost of the model's plan minus best true cost found."""
import numpy as np
from scipy.optimize import minimize
import os
n, m, P, lam = 4, 2, 10, 0.1
beta, F = float(os.environ.get("NLW_BETA", 0.15)), int(os.environ.get("NLW_F", 200))

def make_world(seed):
    r = np.random.default_rng(seed)
    A = np.diag([0.97, 0.9, 0.8, 0.95]) + np.triu(r.normal(0, 0.25, (n, n)), 1)
    return dict(A=A, B=r.normal(0, 0.4, (n, m)), Q=r.normal(0, 1.0, (n, n)))

def true_step(W, z, u):
    return W['A'] @ z + W['B'] @ u + beta * np.sin(W['Q'] @ z)
def true_jac(W, z, u):
    return W['A'] + beta * np.cos(W['Q'] @ z)[:, None] * W['Q'], W['B']

def feats(M, z): return np.tanh(M['R'] @ z + M['b'])
def model_step(M, z, u): return M['Th'] @ np.concatenate([z, u, feats(M, z)])
def model_jac(M, z, u):
    Th = M['Th']; h = feats(M, z)
    return Th[:, :n] + Th[:, n + m:] @ ((1 - h ** 2)[:, None] * M['R']), Th[:, n:n + m]

def cost_grad(step, jac, z0, g, uf):
    U = uf.reshape(P, m); Z = [z0]
    for t in range(P): Z.append(step(Z[-1], U[t]))
    J = sum(np.sum((Z[t] - g) ** 2) for t in range(1, P + 1)) + lam * np.sum(U ** 2)
    gu = np.zeros((P, m)); a = np.zeros(n)
    for t in range(P - 1, -1, -1):          # adjoint: a = dJ/dz_{t+1}
        a = a + 2 * (Z[t + 1] - g)
        Jz, Ju = jac(Z[t], U[t])
        gu[t] = Ju.T @ a + 2 * lam * U[t]
        a = Jz.T @ a
    return J, gu.ravel(), np.array(Z)

def plan(step, jac, z0, g, inits):
    best = None
    for u0 in inits:
        r = minimize(lambda u: cost_grad(step, jac, z0, g, u)[:2], u0, jac=True, method='L-BFGS-B',
                     options=dict(maxiter=300))
        if best is None or r.fun < best.fun: best = r
    return best.x

def new_model(seed, nf=None, ridge=1e-3):
    nf = nf or F; r = np.random.default_rng(10_000 + seed)
    return dict(R=r.normal(0, 1.0, (nf, n)), b=r.normal(0, 0.5, nf), Th=np.zeros((n, n + m + nf)), ridge=ridge)

def fit(M, Zs, Us, Zn):
    ridge = M['ridge']
    X = np.array([np.concatenate([z, u, feats(M, z)]) for z, u in zip(Zs, Us)])
    M['Th'] = np.linalg.solve(X.T @ X + ridge * len(X) * np.eye(X.shape[1]), X.T @ np.array(Zn)).T
    return M

def tasks(seed, k):
    r = np.random.default_rng(seed)
    return [(r.normal(0, 1.0, n), r.normal(0, 1.0, n)) for _ in range(k)]

def evaluate(W, M, test, ustar_cache):
    """mean regret, and per-task model errors: on-plan (along true optimal u*), executed-plan (along u^)."""
    ts = lambda z, u: true_step(W, z, u); tj = lambda z, u: true_jac(W, z, u)
    ms = lambda z, u: model_step(M, z, u); mj = lambda z, u: model_jac(M, z, u)
    reg, e_star, e_hat = [], [], []
    for i, (z0, g) in enumerate(test):
        uh = plan(ms, mj, z0, g, [np.zeros(P * m)])
        if i not in ustar_cache:
            ustar_cache[i] = plan(ts, tj, z0, g, [np.zeros(P * m)])
        us = ustar_cache[i]
        Jh = cost_grad(ts, tj, z0, g, uh)[0]; Js = cost_grad(ts, tj, z0, g, us)[0]
        if Jh < Js:                          # model plan found a better true optimum: refine and keep it
            us = plan(ts, tj, z0, g, [uh]); ustar_cache[i] = us; Js = cost_grad(ts, tj, z0, g, us)[0]
        reg.append(Jh - Js)
        for uu, acc in [(us, e_star), (uh, e_hat)]:
            Zt = cost_grad(ts, tj, z0, g, uu)[2]; Zm = cost_grad(ms, mj, z0, g, uu)[2]
            acc.append(np.sum((Zt - Zm) ** 2) / P)
    return np.mean(reg), np.mean(e_star), np.mean(e_hat), np.median(reg)

if __name__ == '__main__':     # self-checks: adjoint gradient against finite differences
    W = make_world(0); M = new_model(0); M['Th'] = np.random.default_rng(1).normal(0, 0.3, M['Th'].shape)
    z0, g = tasks(0, 1)[0]; u = np.random.default_rng(2).normal(0, 1, P * m)
    for step, jac in [(lambda z, u: true_step(W, z, u), lambda z, u: true_jac(W, z, u)),
                      (lambda z, u: model_step(M, z, u), lambda z, u: model_jac(M, z, u))]:
        J, gr, _ = cost_grad(step, jac, z0, g, u)
        fd = np.array([(cost_grad(step, jac, z0, g, u + 1e-6 * e)[0] - cost_grad(step, jac, z0, g, u - 1e-6 * e)[0]) / 2e-6
                       for e in np.eye(P * m)])
        assert np.max(np.abs(fd - gr)) < 1e-4 * max(1, np.max(np.abs(gr))), np.max(np.abs(fd - gr))
    print('gradient checks passed')
