"""1(a): are hidden-neuron-permuted copies embedded alike by Theta-200M? Seeds fixed. Output: ../results/exp1a.json"""
import json, sys, copy, torch
sys.path.insert(0, "."); from common import *
guard(); dev = "mps"
from theta import WeightSpacePipeline
torch.manual_seed(0); tr, te = data(dev)
zoo = f"{ROOT}/zoo"; os.makedirs(zoo, exist_ok=True)
def get(seed, epochs=8):
    p = f"{zoo}/cnn_s{seed}.pt"
    if os.path.exists(p):
        m = CNN(); m.load_state_dict(torch.load(p)); return m
    torch.manual_seed(seed); m = train(CNN().to(dev), tr, epochs, 1e-3, seed, dev).cpu(); torch.save(m.state_dict(), p); return m
A, B = get(0), get(1)
Ap = permute(A, 123); Ap2 = permute(A, 456)
A2 = train(copy.deepcopy(A).to(dev), tr, 1, 1e-4, 7, dev).cpu()          # near neighbour: 1 more epoch, small lr
la, lp = logits(A, te, dev).cpu(), logits(Ap, te, dev).cpu()
assert (la - lp).abs().max() < 1e-3, "permutation not function preserving"
assert not torch.equal(A.f1.weight, Ap.f1.weight)
pipe = WeightSpacePipeline.from_pretrained(THETA, **KW).to(dev)
def rt(m):
    L = lape_for(pipe, m); e = pipe.encode(m.cpu(), lape=L, batch_size=8); sd = pipe.decode(e, lape=L, batch_size=8).state_dict
    r = CNN(); r.load_state_dict(sd); return r, torch.stack(e.latents).cpu()
nets = {"A": A, "A_perm1": Ap, "A_perm2": Ap2, "A_ft": A2, "B": B}
Z, R, out = {}, {}, {"n_params": sum(p.numel() for p in A.parameters())}
for k, m in nets.items():
    R[k], Z[k] = rt(m); out[f"acc_orig_{k}"] = acc(m, te, dev); out[f"acc_rt_{k}"] = acc(R[k], te, dev)
def d(a, b): return float((Z[a] - Z[b]).norm() / Z[a].norm())
for a, b in [("A", "A_perm1"), ("A_perm1", "A_perm2"), ("A", "A_ft"), ("A", "B"), ("A_perm1", "B")]:
    out[f"latent_reldist_{a}_{b}"] = d(a, b)
# functional agreement of round-tripped nets with the original A's predictions
pa = logits(A, te, dev).argmax(1).cpu()
for k in nets: out[f"agree_rt_{k}_with_A"] = float((logits(R[k], te, dev).argmax(1).cpu() == pa).float().mean())
print(json.dumps(out, indent=1)); os.makedirs(os.path.dirname(os.path.abspath(__file__))+"/../results", exist_ok=True); json.dump(out, open(os.path.dirname(os.path.abspath(__file__))+"/../results/exp1a" + TAG + ".json", "w"), indent=1)
