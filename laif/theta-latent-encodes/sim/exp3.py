"""3: interpolation between independently trained nets: weight path, Git Re-Basin matched path, Theta latent path (raw and matched). Fixed seeds."""
import json, sys, torch
sys.path.insert(0, "."); from common import *
guard(); dev = "mps"
from theta import WeightSpacePipeline
from theta.pipeline_weight_space import EncodedModel
HERE = os.path.dirname(os.path.abspath(__file__))
tr, te = data(dev)
nets = []
for s in range(6):
    m = CNN(); m.load_state_dict(torch.load(f"{ROOT}/zoo/cnn_s{s}.pt")); nets.append(m)
pipe = WeightSpacePipeline.from_pretrained(THETA, **KW).to(dev); L = lape_for(pipe, nets[0])
enc = lambda m: pipe.encode(m, lape=L, batch_size=8)
def dec(lat, ref):
    r = CNN(); r.load_state_dict(pipe.decode(EncodedModel(latents=lat, state_dict=ref.state_dict()), lape=L, batch_size=8).state_dict); return r
def wmix(a, b, t):
    r = CNN(); r.load_state_dict({k: (1 - t) * a.state_dict()[k] + t * b.state_dict()[k] for k in a.state_dict()}); return r
def lmix(ea, eb, t): return [(1 - t) * x + t * y for x, y in zip(ea.latents, eb.latents)]
ts = [0, .25, .5, .75, 1]; res = []
for a, b in [(0, 1), (2, 3), (4, 5)]:
    A, B = nets[a], nets[b]; Bm = match_to(A, B)
    eA, eB, eBm = enc(A), enc(B), enc(Bm)
    row = {"pair": [a, b], "ends": [acc(A, te, dev), acc(B, te, dev)],
           "weight": [acc(wmix(A, B, t), te, dev) for t in ts], "weight_matched": [acc(wmix(A, Bm, t), te, dev) for t in ts],
           "latent": [acc(dec(lmix(eA, eB, t), A), te, dev) for t in ts], "latent_matched": [acc(dec(lmix(eA, eBm, t), A), te, dev) for t in ts]}
    res.append(row); print(json.dumps({k: ([round(x, 3) for x in v] if k != "pair" else v) for k, v in row.items()}), flush=True)
summ = {k: [float(np.mean([r[k][i] for r in res])) for i in range(len(ts))] for k in res[0] if k not in ("pair", "ends")}
print(json.dumps(summ, indent=1)); json.dump({"ts": ts, "per_pair": res, "summary": summ}, open(HERE + "/../results/exp3" + TAG + ".json", "w"), indent=1)
