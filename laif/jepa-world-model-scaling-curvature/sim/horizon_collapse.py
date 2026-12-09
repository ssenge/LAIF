"""Collapse test of the horizon scaling form E_H(C) = (2kH)^((1-b)/c) Phi(C / (2kH)^((b+1)/c)) in the exact
population model of horizon_pop.py."""
import numpy as np, sys
b, c, k, N = float(sys.argv[1]), float(sys.argv[2]), 0.5, 40000
i = np.arange(1, N + 1.0); v = i ** -b
# c > 0: persistence grows with the index (slow modes learned last); c < 0: slow modes learned first
rho = 1 - k * i ** -c if c > 0 else np.exp(-1e-4 * i ** -c)
def excess(K, t, H):
    rh = np.where(i <= K, rho * (1 - np.exp(-v * t)), 0.0)
    G = lambda q: np.where(q > 0, q * (1 - q ** H) / (1 - q), 0.0)   # sum_{s=1}^H q^s
    return (v * (G(rho ** 2) - 2 * G(rho * rh) + G(rh ** 2)) / H).sum()
Ks = np.unique(np.round(np.logspace(0, np.log10(N), 50)).astype(int))
ts = np.logspace(0, 13, 90)
curves = {}
for H in [int(h) for h in sys.argv[3].split(',')]:
    pts = sorted((K * t, excess(K, t, H)) for K in Ks for t in ts)
    fr, best = [], np.inf
    for C, e in pts:
        if e < best: best = e; fr.append((C, e))
    fr = np.log10(np.array(fr)); u = np.log10(2 * k * H)
    curves[H] = (fr[:, 0] - (b + 1) / c * u, fr[:, 1] - (1 - b) / c * u, fr[:, 0], fr[:, 1])
    x, y = fr[:, 0], fr[:, 1]
    sl = ['%.0f:%+.2f' % (z, np.polyfit(x[(x > z - .75) & (x < z + .75)], y[(x > z - .75) & (x < z + .75)], 1)[0]) for z in range(2, 17, 2)]
    print('H %2d raw slopes' % H, ' '.join(sl), flush=True)
cut = float(sys.argv[4]) if len(sys.argv) > 4 else 13   # raw log10 C beyond which the finite mode count N matters
Hs = sorted(curves); gaps = []
for a, bb in zip(Hs[:-1], Hs[1:]):
    ca, cb = curves[a], curves[bb]
    ma, mb = ca[2] < cut, cb[2] < cut
    lo, hi = max(ca[0][ma][0], cb[0][mb][0]) + .5, min(ca[0][ma][-1], cb[0][mb][-1])
    xs = np.linspace(lo, hi, 40)
    d = np.abs(np.interp(xs, ca[0][ma], ca[1][ma]) - np.interp(xs, cb[0][mb], cb[1][mb]))
    gaps.append(d.max())
    print('H %d vs %d: rescaled x %.1f..%.1f, max |diff| %.3f, mean %.3f' % (a, bb, lo, hi, d.max(), d.mean()))
print('predicted slopes in C: before %.3f, after %.3f' % ((1 + c - b) / (b + 1), (1 - b) / (b + 1)))
if c > 0:   # case A: the collapse tightens as H grows, and the slopes match theta(1+c-b) early, theta(1-b) late
    assert all(g2 < g1 for g1, g2 in zip(gaps, gaps[1:])), gaps
    x, y = curves[Hs[-1]][2], curves[Hs[-1]][3]; m = (x > 1) & (x < 3)
    assert abs(np.polyfit(x[m], y[m], 1)[0] - (1 + c - b) / (b + 1)) < 0.03
    x, y = curves[Hs[0]][2], curves[Hs[0]][3]; m = (x > 9) & (x < 11)
    assert abs(np.polyfit(x[m], y[m], 1)[0] - (1 - b) / (b + 1)) < 0.03
    print('checks passed')
