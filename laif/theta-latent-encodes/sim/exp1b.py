"""1(b): does reference-free canonicalisation (sort by incoming norm) or matching to a reference change Theta-200M's reconstruction? Fixed seeds."""
import json, sys, torch
sys.path.insert(0, "."); from common import *
guard(); dev = "mps"
from theta import WeightSpacePipeline
tr, te = data(dev); zoo = f"{ROOT}/zoo"; os.makedirs(zoo, exist_ok=True)
def get(seed, epochs=8):
    p = f"{zoo}/cnn_s{seed}.pt"
    if os.path.exists(p):
        m = CNN(); m.load_state_dict(torch.load(p)); return m
    torch.manual_seed(seed); m = train(CNN().to(dev), tr, epochs, 1e-3, seed, dev).cpu(); torch.save(m.state_dict(), p); return m
nets = [get(s) for s in range(6)]
# --- sanity: every transformation preserves the function, canon is permutation-invariant, matching beats identity
def rand_perm(m, s):
    g = torch.Generator().manual_seed(s); return permute(m, s)
lg = lambda m: logits(m, te, dev, 500).cpu()
for m in nets:
    for v in (canon(m), rand_perm(m, 5), match_to(nets[0], m)): assert (lg(v) - lg(m)).abs().max() < 1e-3
    assert torch.allclose(canon(m).f1.weight, canon(rand_perm(m, 9)).f1.weight, atol=1e-6)
dist = lambda a, b: float(sum(((a.state_dict()[k] - b.state_dict()[k]) ** 2).sum() for k in a.state_dict()) ** .5)
for m in nets[1:]: assert dist(nets[0], match_to(nets[0], m)) < dist(nets[0], m), "matching must reduce distance"
pipe = WeightSpacePipeline.from_pretrained(THETA, **KW).to(dev)
def rt(m):
    L = lape_for(pipe, m); e = pipe.encode(m, lape=L, batch_size=8); sd = pipe.decode(e, lape=L, batch_size=8).state_dict
    r = CNN(); r.load_state_dict(sd); err = float(sum(((sd[k] - v) ** 2).sum() for k, v in m.state_dict().items()) ** .5 / sum((v ** 2).sum() for v in m.state_dict().values()) ** .5)
    return r, torch.stack(e.latents).cpu(), err
res = {}
for s, m in enumerate(nets):
    variants = {"raw": m, "perm1": rand_perm(m, 101 + s), "perm2": rand_perm(m, 202 + s), "canon": canon(m)}
    if s > 0: variants["match_ref0"] = match_to(nets[0], m)
    row, Z = {}, {}
    for k, v in variants.items():
        r, Z[k], err = rt(v); row[k] = {"acc_orig": acc(v, te, dev), "acc_rt": acc(r, te, dev), "relerr": err}
    row["latent_reldist_canon_vs_canon_of_perm"] = float((rt(canon(variants["perm1"]))[1] - Z["canon"]).norm() / Z["canon"].norm())
    res[f"seed{s}"] = row; print(s, json.dumps({k: (round(v["acc_rt"], 4), round(v["relerr"], 3)) for k, v in row.items() if isinstance(v, dict)}), flush=True)
keys = ["raw", "perm1", "perm2", "canon", "match_ref0"]
summ = {k: {"acc_drop_mean": float(np.mean([r[k]["acc_orig"] - r[k]["acc_rt"] for r in res.values() if k in r])),
            "acc_drop_std": float(np.std([r[k]["acc_orig"] - r[k]["acc_rt"] for r in res.values() if k in r])),
            "relerr_mean": float(np.mean([r[k]["relerr"] for r in res.values() if k in r])), "n": sum(k in r for r in res.values())} for k in keys}
print(json.dumps(summ, indent=1)); os.makedirs(os.path.dirname(os.path.abspath(__file__))+"/../results", exist_ok=True)
json.dump({"per_seed": res, "summary": summ}, open(os.path.dirname(os.path.abspath(__file__))+"/../results/exp1b" + TAG + ".json", "w"), indent=1)
