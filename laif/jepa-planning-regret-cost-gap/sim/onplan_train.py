"""Data regimes for training the models of select_models.py in the nonlinear world of nlworld.py.
Regimes (same number B of true-environment transitions, same model, same ridge one-step fit):
  offline  states ~ N(0, I), actions ~ N(0, I) (one-step transitions)
  rollout  random-action rollouts of P steps from training start states
  onplan   K rounds: plan with the current model on fresh training tasks, execute, aggregate, refit (round 0: rollout)
  mix      as onplan, but each round half on-plan, half random-action rollouts
  oracle   transitions along the true optimal plans of training tasks
proxies(): one-step validation error (offline law) and random-action P-step error on held-out start states."""
import numpy as np, sys, json
import nlworld as w
P, n, m, K = w.P, w.n, w.m, 5

def rollout(W, z0, U):
    Z = [z0]
    for u in U: Z.append(w.true_step(W, Z[-1], u))
    return Z

def collect(W, M, regime, B, seed):
    r = np.random.default_rng(seed); Zs, Us, Zn = [], [], []
    def add_traj(z0, U):
        Z = rollout(W, z0, U)
        for t in range(P): Zs.append(Z[t]); Us.append(U[t]); Zn.append(Z[t + 1])
    tsk = iter(w.tasks(seed + 777, 10 * B))
    if regime == 'offline':
        for _ in range(B):
            z, u = r.normal(0, 1, n), r.normal(0, 1, m); Zs.append(z); Us.append(u); Zn.append(w.true_step(W, z, u))
        return w.fit(M, Zs, Us, Zn)
    if regime == 'rollout':
        for _ in range(B // P): add_traj(next(tsk)[0], r.normal(0, 1, (P, m)))
        return w.fit(M, Zs, Us, Zn)
    if regime == 'oracle':
        ts = lambda z, u: w.true_step(W, z, u); tj = lambda z, u: w.true_jac(W, z, u)
        for _ in range(B // P):
            z0, g = next(tsk); add_traj(z0, w.plan(ts, tj, z0, g, [np.zeros(P * m)]).reshape(P, m))
        return w.fit(M, Zs, Us, Zn)
    per = B // (K * P)                           # episodes per round
    for _ in range(per): add_traj(next(tsk)[0], r.normal(0, 1, (P, m)))
    M = w.fit(M, Zs, Us, Zn)
    for k in range(1, K):
        ms = lambda z, u: w.model_step(M, z, u); mj = lambda z, u: w.model_jac(M, z, u)
        for e in range(per):
            z0, g = next(tsk)
            if regime == 'mix' and e % 2: add_traj(z0, r.normal(0, 1, (P, m)))
            else: add_traj(z0, w.plan(ms, mj, z0, g, [np.zeros(P * m)]).reshape(P, m))
        M = w.fit(M, Zs, Us, Zn)
    return M

def proxies(W, M, test, seed):
    r = np.random.default_rng(seed + 99)
    one = np.mean([np.sum((w.true_step(W, z, u) - w.model_step(M, z, u)) ** 2)
                   for z, u in zip(r.normal(0, 1, (1000, n)), r.normal(0, 1, (1000, m)))])
    rr = []
    for z0, _ in test:
        U = r.normal(0, 1, (P, m)); Zt = rollout(W, z0, U); Zm = [z0]
        for u in U: Zm.append(w.model_step(M, Zm[-1], u))
        rr.append(np.sum((np.array(Zt) - np.array(Zm)) ** 2) / P)
    return one, np.mean(rr)
