"""Fixed coupled system, 300 random model errors Dl of fixed Frobenius norm (= fixed one-step error).
Spread of regret / proxy across models, for: one-step, random-action P-step, on-plan, exact first-order."""
import numpy as np
exec(open('onplan_nonnormal.py').read().split('ratios = []')[0])
for seed in range(3):
    rng = np.random.default_rng(10 + seed)
    A = np.diag(rng.uniform(0.3, 0.98, n)) + 2.0 * np.triu(rng.normal(0, 0.3, (n, n)), 1)
    A *= 0.98 / max(1, max(abs(np.linalg.eigvals(A)))); B = rng.normal(0, 1, (n, m))
    Phi, G = blocks(A, B); K = gains(Phi, G)
    def cost(Phi_, G_, U0, Ug):
        c0 = Phi_ + G_ @ U0; cg = G_ @ Ug - S
        return np.sum(c0**2) + np.sum(cg**2) + lam * (np.sum(U0**2) + np.sum(Ug**2))
    opt = cost(Phi, G, -K @ Phi, K @ S); out = {k: [] for k in ['one', 'Pstep', 'onplan']}
    for t in range(300):
        Dl = rng.normal(0, 1, (n, n)) * rng.uniform(0, 1, (n, n)) ** 3; Dl *= 1e-4 / np.linalg.norm(Dl)
        Phih, Gh = blocks(A + Dl, B); Kh = gains(Phih, Gh)
        R = cost(Phi, G, -Kh @ Phih, Kh @ S) - opt
        e0 = (Phih - Phi) - (Gh - G) @ K @ Phi; eg = (Gh - G) @ K @ S
        out['onplan'].append(R / (np.sum(e0**2) + np.sum(eg**2)))
        out['one'].append(R / 1e-8)
        out['Pstep'].append(R / (np.sum((Phih - Phi)**2) + np.sum((Gh - G)**2)))
    sp = {k: max(v) / min(v) for k, v in out.items()}
    assert sp['onplan'] < 5 and sp['onplan'] < sp['Pstep'] < sp['one']
    print('seed', seed, '  '.join('%s spread %.1f' % (k, max(v) / min(v)) for k, v in out.items()))
