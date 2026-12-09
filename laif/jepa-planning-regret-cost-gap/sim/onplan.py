"""First-order regret: R ~ |A^{-1/2}(G^T e + dG^T r*)|^2, A = G^T G + lam I, e = model error of the trajectory
under the planner's own optimal actions u*, r* = optimal tracking residual. Compare R with E|e|^2 per mode."""
import numpy as np, sys
exec(open('proxy.py').read().split('vst = v')[0])
d = 1e-4
def onplan(r, rh):   # E over z0, g ~ N(0,1) of |e|^2, e = (ah - a) z0 + (Gh - G) u*, u* = -Mt a z0 + Mt 1 g
    a, G = mats(r, P); ah, Gh = mats(rh, P); one = np.ones(P)
    Mt = np.linalg.solve(G.T @ G + lam * np.eye(P), G.T)
    e0 = (ah - a) - (Gh - G) @ Mt @ a; eg = (Gh - G) @ Mt @ one
    return e0 @ e0 + eg @ eg
rhos = np.linspace(0.0, 0.995, 200)
for lam_ in [0.3, 0.03, 0.003]:
    for P_ in [4, 12, 30]:
        P, lam = P_, lam_
        q = np.array([regret(r, r + d) / onplan(r, r + d) for r in rhos])
        print('lam %.3f P %2d  regret / on-plan error: %.3g..%.3g (spread %.2f)' % (lam, P, q.min(), q.max(), q.max() / q.min()))
        assert q.max() <= 1.0 + 1e-3 or lam_ > 0.01
