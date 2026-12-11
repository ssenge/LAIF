"""4: in-distribution check. BERT-tiny (L2 H128, shapes in Theta's training collection), real LAPE from the store.
(a) permute MLP hidden units: latent distance of permuted copy vs fine-tuned copy, on changed vs unchanged tokens;
(b) task-arithmetic merge of two fine-tunes (SST-2 -> labels 0/1, AG News -> labels 2..5, one 6-way head, each task read from its own logit slice), weight vs latent. Fixed seeds."""
import json, sys, torch, pandas as pd
sys.path.insert(0, "."); from common import *
guard(); dev = "mps"
from transformers import BertForSequenceClassification, BertTokenizerFast
from theta import WeightSpacePipeline
from theta.pipeline_weight_space import EncodedModel
HERE = os.path.dirname(os.path.abspath(__file__))
tok = BertTokenizerFast(f"{ROOT}/dl/bert-tiny/vocab.txt", do_lower_case=True)
def load(task, split, n=None, off=0):
    if task == "ag_news":
        d = pd.read_parquet(f"{ROOT}/data/ag_news/data/{'train' if split == 'train' else 'test'}-00000-of-00001.parquet").sample(frac=1, random_state=0)
        d = d.rename(columns={"text": "sentence"})
    else: d = pd.read_parquet(f"{ROOT}/data/glue/{task}/{split}-00000-of-00001.parquet")
    if n: d = d.iloc[:n]
    e = tok(list(d["sentence"]), padding="max_length", truncation=True, max_length=64, return_tensors="pt")
    return e["input_ids"].to(dev), e["attention_mask"].to(dev), (torch.tensor(d["label"].values) + off).to(dev)
S_tr, S_va = load("sst2", "train", 8000), load("sst2", "validation"); C_tr, C_va = load("ag_news", "train", 8000, 2), load("ag_news", "test", 1500, 2)
def base():
    torch.manual_seed(0); return BertForSequenceClassification.from_pretrained(f"{ROOT}/dl/bert-tiny", num_labels=6)
@torch.no_grad()
def ev(m, d):
    m = copy.deepcopy(m).to(dev).eval(); ids, am, y = d; off = 0 if int(y.max()) < 2 else 2
    lg = lambda i: m(input_ids=ids[i:i+256], attention_mask=am[i:i+256]).logits[:, off:off + (2 if off == 0 else 4)].argmax(1) + off
    return float(sum((lg(i) == y[i:i+256]).sum() for i in range(0, len(y), 256))) / len(y)
def finetune(m, d, seed, epochs=2, lr=5e-5, bs=32):
    m = copy.deepcopy(m).to(dev).train(); opt = torch.optim.AdamW(m.parameters(), lr=lr); g = torch.Generator().manual_seed(seed); ids, am, y = d
    for _ in range(epochs):
        p = torch.randperm(len(y), generator=g).to(dev)
        for i in range(0, len(y), bs):
            b = p[i:i+bs]; opt.zero_grad(); F.cross_entropy(m(input_ids=ids[b], attention_mask=am[b]).logits, y[b]).backward(); opt.step()
    return m.cpu().eval()
def permute_mlp(m, seed):
    m = copy.deepcopy(m); g = torch.Generator().manual_seed(seed)
    for l in m.bert.encoder.layer:
        p = torch.randperm(l.intermediate.dense.weight.shape[0], generator=g)
        l.intermediate.dense.weight.data = l.intermediate.dense.weight.data[p].clone(); l.intermediate.dense.bias.data = l.intermediate.dense.bias.data[p].clone()
        l.output.dense.weight.data = l.output.dense.weight.data[:, p].clone()
    return m
A = base(); F1 = finetune(A, S_tr, 1); F2 = finetune(A, C_tr, 2)
Ap1, Ap2, F1p = permute_mlp(A, 11), permute_mlp(A, 12), permute_mlp(F1, 13)
ids = S_va[0][:64]; am = S_va[1][:64]
with torch.no_grad():
    for a, b in [(A, Ap1), (F1, F1p)]: assert (a.eval()(input_ids=ids.cpu(), attention_mask=am.cpu()).logits - b.eval()(input_ids=ids.cpu(), attention_mask=am.cpu()).logits).abs().max() < 1e-4
pipe = WeightSpacePipeline.from_pretrained(THETA, **KW).to(dev); store = pipe.lape_resolver.store
def lape_hf(m):
    out = {}
    for k, v in m.state_dict().items():
        if not v.is_floating_point() or not v.numel(): continue
        s = f"name: {k}, shape: {tuple(v.shape)}"
        if s in store.index: continue
        alt = f"name: {k.split('.')[0]}.{k.split('.')[1]}, shape: ({2 if v.ndim == 1 else 2}{', ' + str(v.shape[1]) if v.ndim == 2 else ''})".replace("(2, ", "(2, ")
        alt = f"name: {k}, shape: ({2}, {v.shape[1]})" if v.ndim == 2 else f"name: {k}, shape: (2,)"
        assert alt in store.index, (k, v.shape); out[k] = store.embeddings[store.index[alt]]; print("borrowed LAPE", k, "from 2-class head", flush=True)
    return out
L = lape_hf(A)
def enc(m): return pipe.encode(m, lape=L, batch_size=8)
def dec(lat, ref):
    sd = pipe.decode(EncodedModel(latents=lat, state_dict={k: v.detach().cpu() for k, v in ref.state_dict().items()}), lape=L, batch_size=8).state_dict
    r = copy.deepcopy(ref); r.load_state_dict({**ref.state_dict(), **sd}); return r
out = {"n_params": sum(p.numel() for p in A.parameters())}
E = {k: enc(m) for k, m in dict(A=A, Ap1=Ap1, Ap2=Ap2, F1=F1, F2=F2, F1p=F1p).items()}
tokens = {k: torch.cat([w.tokens for w in pipe.prepare_state({kk: v.detach().cpu() for kk, v in m.state_dict().items()}, L)]) for k, m in dict(A=A, Ap1=Ap1, F1=F1, F2=F2, F1p=F1p).items()}
Z = {k: torch.cat(e.latents) for k, e in E.items()}
def reld(a, b, ta=None, tb=None):
    r = (Z[a] - Z[b]).norm(dim=-1) / Z[a].norm(dim=-1).clamp_min(1e-9)
    if ta is None: return float(r.mean())
    ch = ((tokens[ta] - tokens[tb]).abs().sum(-1) > 0).reshape(-1)[: len(r)]
    return float(r[ch].mean()), float(r[~ch].mean()), float(ch.float().mean())
out["tokens_total"] = len(Z["A"])
out["A_vs_Aperm (changed, unchanged, frac changed)"] = reld("A", "Ap1", "A", "Ap1"); out["Aperm1_vs_Aperm2_all"] = reld("Ap1", "Ap2")
out["A_vs_F1 (changed, unchanged, frac)"] = reld("A", "F1", "A", "F1"); out["F1_vs_F2_all"] = reld("F1", "F2"); out["F1_vs_F1perm (changed, unchanged, frac)"] = reld("F1", "F1p", "F1", "F1p")
for nm, m in dict(A=A, F1=F1, F2=F2).items(): out[f"orig_{nm}"] = (ev(m, S_va), ev(m, C_va))
rt = {k: dec(E[k].latents, m) for k, m in dict(A=A, F1=F1, F2=F2, Ap1=Ap1).items()}
for k in rt: out[f"rt_{k}"] = (ev(rt[k], S_va), ev(rt[k], C_va))
def wc(ms, ws):
    r = copy.deepcopy(A); r.load_state_dict({k: sum(w * m.state_dict()[k] for m, w in zip(ms, ws)) if A.state_dict()[k].is_floating_point() else A.state_dict()[k] for k in A.state_dict()}); return r
def lc(es, ws): return [sum(w * e.latents[i] for e, w in zip(es, ws)) for i in range(len(es[0].latents))]
out["wavg"] = (ev(wc([F1, F2], [.5, .5]), S_va), ev(wc([F1, F2], [.5, .5]), C_va))
dA = rt["A"]
for lam in (0.5, 0.75, 1.0):
    w = [1 - 2 * lam, lam, lam]; m = wc([A, F1, F2], w); out[f"TA_{lam}"] = (ev(m, S_va), ev(m, C_va))
    dz = dec(lc([E["A"], E["F1"], E["F2"]], w), A); out[f"latentTA_{lam}"] = (ev(dz, S_va), ev(dz, C_va))
    rr = wc([A, dz, dA], [1, 1, -1]); out[f"latentTA_resid_{lam}"] = (ev(rr, S_va), ev(rr, C_va))
print(json.dumps(out, indent=1)); json.dump(out, open(HERE + "/../results/exp4" + TAG + ".json", "w"), indent=1)
