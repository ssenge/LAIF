"""2: latent vs weight-space merging of two class-split fine-tunes of one base net (task-arithmetic setting), Theta-200M. Seeds fixed."""
import json, sys, torch
sys.path.insert(0, "."); from common import *
guard(); dev = "mps"
from theta import WeightSpacePipeline
from theta.pipeline_weight_space import EncodedModel
HERE = os.path.dirname(os.path.abspath(__file__))
tr, te = data(dev)
A = CNN(); A.load_state_dict(torch.load(f"{ROOT}/zoo/cnn_s0.pt"))
pipe = WeightSpacePipeline.from_pretrained(THETA, **KW).to(dev); L = lape_for(pipe, A)
def enc(m): return pipe.encode(m, lape=L, batch_size=8)
def dec(lat, ref):
    sd = pipe.decode(EncodedModel(latents=lat, state_dict=ref.state_dict()), lape=L, batch_size=8).state_dict
    r = CNN(); r.load_state_dict(sd); return r
def comb(ms, ws):  # linear combination of CNNs in weight space
    r = CNN(); r.load_state_dict({k: sum(w * m.state_dict()[k] for m, w in zip(ms, ws)) for k in A.state_dict()}); return r
def lcomb(es, ws): return [sum(w * e.latents[i] for e, w in zip(es, ws)) for i in range(len(es[0].latents))]
def acc_sub(m, cls):
    X, Y = te; msk = torch.isin(Y, torch.tensor(cls, device=dev)); return acc(m, (X[msk], Y[msk]), dev)
res = []
for split in range(3):
    g = torch.Generator().manual_seed(1000 + split); perm = torch.randperm(10, generator=g).tolist(); c1, c2 = sorted(perm[:5]), sorted(perm[5:])
    Fs = []
    for cls, sd in ((c1, 1), (c2, 2)):
        msk = torch.isin(tr[1], torch.tensor(cls, device=dev)); sub = (tr[0][msk], tr[1][msk])
        Fs.append(train(copy.deepcopy(A).to(dev), sub, 3, 3e-4, 50 * split + sd, dev).cpu())
    F1, F2 = Fs; eA, e1, e2 = enc(A), enc(F1), enc(F2)
    ev = lambda m: (acc_sub(m, c1), acc_sub(m, c2))
    row = {"classes": [c1, c2], "A": ev(A), "F1": ev(F1), "F2": ev(F2)}
    dA = dec(eA.latents, A); row["rt_A"] = ev(dA)
    row["rt_F1"] = ev(dec(e1.latents, F1)); row["rt_F2"] = ev(dec(e2.latents, F2))
    row["wavg"] = ev(comb([F1, F2], [.5, .5]))
    for lam in (0.5, 0.75, 1.0):
        row[f"TA_{lam}"] = ev(comb([A, F1, F2], [1 - 2 * lam, lam, lam]))
        z = lcomb([eA, e1, e2], [1 - 2 * lam, lam, lam]); dz = dec(z, A)
        row[f"latentTA_{lam}"] = ev(dz)
        # decoder-residual correction: base weights + (decode(z') - decode(zA))
        row[f"latentTA_resid_{lam}"] = ev(comb([A, dz, dA], [1, 1, -1]))
    row["latentAvg"] = ev(dec(lcomb([e1, e2], [.5, .5]), A))
    res.append(row); print(split, {k: [round(x, 3) for x in v] for k, v in row.items() if k != "classes"}, flush=True)
mean = lambda k: [float(np.mean([r[k][i] for r in res])) for i in (0, 1)]
summ = {k: mean(k) + [float(np.mean(mean(k)))] for k in res[0] if k != "classes"}
print(json.dumps(summ, indent=1)); json.dump({"per_split": res, "summary": summ}, open(HERE + "/../results/exp2" + TAG + ".json", "w"), indent=1)
