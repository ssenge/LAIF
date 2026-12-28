"""Second, separately written evaluation of the plans behind the bound for all connected graphs (Theorem 4): floating point on a grid of p, no proof."""
import json, sys, numpy as np
P = np.concatenate([np.geomspace(1e-7, 1e-2, 400), np.linspace(0.01, 1, 4000)]); top = 0; ends = []
for fn in sys.argv[1:]:
    c = json.load(open(fn)); ends.append((min(c['lams']), max(c['lams'])))
    for la in c['lams']:
        mix = np.zeros(len(P)); inn = 0.0
        for q in c['plan']:
            types, sw, (phi, d, w) = q['design']; f = np.array([t[0] for t in types]); D = np.array([t[1] for t in types]); mu = min(la, 1 - la)
            assert abs(f.sum() - 1) < 1e-9 and f.min() >= 0 and 0 < phi <= 1 and d >= 1
            leafpow = lambda n: np.exp(np.log(np.maximum((f[None, :] * (1 - P)[:, None] ** n[None, :]).sum(1), 1e-300)) / P)
            S, I = [np.ones(len(P))], [1.0]; M = 0
            for j in range(D.shape[1]):
                zero = f[D[:, j] == 0].sum(); M += 2 if (sw[j] == 1 or zero == 0) else 1
                S.append(leafpow(D[:, :j + 1].sum(1))); I.append(np.exp(-M)); t = 2 * (1 - la) + la * (f * (D[:, j] + 1) * (D[:, j] > 0)).sum() + sw[j] * mu * zero
                mix += q['mu'] * t * (S[-2] + S[-1]) / 2; inn += q['mu'] * t * (I[-2] + I[-1]) / 2
            t = 2 * (1 - la) + la * phi * (d + 1) + w * mu * (1 - phi); r = np.exp(np.log(np.maximum(1 - phi + phi * (1 - P) ** d, 1e-300)) / P); ri = np.exp(-(2 if (w == 1 or phi == 1) else 1))
            mix += q['mu'] * S[-1] * t * (1 + r) / (2 * (1 - r)); inn += q['mu'] * I[-1] * t * (1 + ri) / (2 * (1 - ri))
        print(fn.split('/')[-1], la, 'leaf laws %.6f' % mix.max(), 'inner %.6f' % inn); top = max(top, mix.max(), inn)
ends.sort(); reach = 0
for a, b in ends:
    if a <= reach: reach = max(reach, b)
print('largest value %.6f, range of la covered from 0 to %.2f' % (top, reach)); assert reach == 1 and top <= 1.6684
