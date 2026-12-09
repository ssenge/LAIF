"""Model selection: per seed, 60 models (5 data regimes x feature counts 50..400 x ridge 1e-4..1e-2, budget 1500).
Spearman correlation, within seed, of held-out mean and median regret with each error measure."""
import numpy as np, sys, json
import nlworld as w, onplan_train as o
seed = int(sys.argv[1]); W = w.make_world(seed); test = w.tasks(50_000 + seed, 200); cache = {}; out = []
for nf in [50, 100, 200, 400]:
    for ridge in [1e-4, 1e-3, 1e-2]:
        for regime in ['offline', 'rollout', 'onplan', 'mix', 'oracle']:
            M = o.collect(W, w.new_model(seed, nf, ridge), regime, 1500, 1000 * seed + 1500)
            reg, es, eh, med = w.evaluate(W, M, test, cache); one, rr = o.proxies(W, M, test, seed)
            out.append(dict(seed=seed, nf=nf, ridge=ridge, regime=regime, regret=reg, regret_med=med, e_star=es,
                            e_hat=eh, one=one, rand=rr)); print(json.dumps(out[-1]), flush=True)
json.dump(out, open('select_%d.json' % seed, 'w'))
