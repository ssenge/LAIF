"""Summary of select_models.py: per seed, Spearman correlation across the 60 models between held-out regret and each
error measure, and the regret of the model each measure selects, relative to the best of the 60."""
import json, glob, numpy as np
from scipy.stats import spearmanr
rows = sum((json.load(open(f)) for f in sorted(glob.glob('select_*.json'))), [])
seeds = sorted({r['seed'] for r in rows})
names = dict(one='one-step validation error', rand='rollout error, random actions',
             e_star='rollout error along true optimal plans', e_hat='rollout error along the executed model plan')
res = {}
for p in names:
    rs = {k: [spearmanr([r[k] for r in rows if r['seed'] == s], [r[p] for r in rows if r['seed'] == s])[0] for s in seeds]
          for k in ['regret', 'regret_med']}
    q = []
    for s in seeds:
        R = [r for r in rows if r['seed'] == s]; q.append(min(R, key=lambda r: r[p])['regret'] / min(r['regret'] for r in R))
    res[p] = (np.mean(rs['regret']), np.std(rs['regret'], ddof=1) / np.sqrt(len(seeds)), np.mean(rs['regret_med']), np.mean(q))
    print('%-45s Spearman mean regret %.2f +- %.2f | median regret %.2f | selected/best %.2f' % ((names[p],) + res[p]))
assert res['e_hat'][0] > max(res[p][0] for p in ['one', 'rand', 'e_star'])
assert res['e_hat'][3] < min(res[p][3] for p in ['one', 'rand'])
