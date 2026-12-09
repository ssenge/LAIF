"""Fits four compute laws to the frontier of the h-step rollout error (rows from wm_scaling.py) on all but the
last decades of compute and reports the mean absolute error on the held-out last decades and the bias of E."""
import numpy as np, sys
from scipy.optimize import least_squares
import wm_scaling as w
Hh = int(sys.argv[1]) if len(sys.argv) > 1 else 9
R = np.load('wm_rows.npy'); R = R[np.argsort(R[:, 2])]
R = np.c_[R[:, :3], R[:, 3:3 + Hh].mean(1)]; E_true = w.rollout_l1(w.A, w.Bm)[:Hh].mean()
front, best = [], np.inf
for K, t, C, L in R:
    if L < best: best = L; front.append((np.log(C), L, K))
F = np.array(front); lc, L = F[:, 0], F[:, 1]; m = lc.mean()
phis = {'roll': lambda x: (1 - np.exp(-x)) ** 2, 'logi': lambda x: x / (1 + x)}
def fit(name, lcf, Lf):
    z = lcf - m; best = None
    for st in [(0, -1, .3, 0, 0), (0, -2, .6, 0, 0), (0, -1, .2, 1, 0), (0, -3, .5, -1, 0)]:
        if name == 'first':  f = lambda p, z=z: p[0] + np.exp(p[1] - p[2] * z); p0 = [Lf.min() - .01, np.log(Lf.max() - Lf.min()), .3]
        elif name == 'second': f = lambda p, z=z: p[0] + np.exp(p[1] - p[2] * z - p[3] * z * z); p0 = [Lf.min() - .01, np.log(Lf.max() - Lf.min()), .3, st[3] * .01]
        else: f = lambda p, z=z, ph=phis[name]: p[0] + np.exp(p[1]) * ph(np.exp(-p[2] * (z - p[3]))); p0 = [Lf.min() - .01, np.log(Lf.max() - Lf.min()), st[2] + .1, st[3]]
        try: r = least_squares(lambda p: f(p) - Lf, p0)
        except Exception: continue
        if best is None or r.cost < best[0].cost: best = (r, f)
    r, f = best
    g = lambda x: f(r.x, z=x - m); g.p = r.x; return g
if __name__ == '__main__':
    print('H', Hh, 'frontier points', len(F), 'C range %.1e..%.1e' % (np.exp(lc[0]), np.exp(lc[-1])), 'L %.4f..%.4f' % (L.max(), L.min()))
    for dec in [0.6, 1.0]:
        tr = lc < lc[-1] - dec * np.log(10); lo = lc > lc[0] + 0.0
        msk = tr & lo
        out = []; errs = {}
        for nm in ['first', 'second', 'roll', 'logi']:
            g = fit(nm, lc[msk], L[msk])
            errs[nm] = np.abs(g(lc[~tr]) - L[~tr]).mean()
            out.append('%s err %.1e E %+.4f' % (nm, errs[nm], g.p[0] - E_true))
            if nm == 'roll': out[-1] += ' a %.2f lnC0 %.2f' % (g.p[2], g.p[3] + m)
        print('held-out last %.1f decades:' % dec, ' | '.join(out))
        assert errs['first'] > errs['second'] > max(errs['roll'], errs['logi'])
