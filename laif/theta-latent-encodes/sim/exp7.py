"""7: local behaviour of D(E(.)): gain ||DE(w+d)-DE(w)|| / ||d|| and cosine(DE(w+d)-DE(w), d) for Gaussian d and for real fine-tune deltas.
Models: ResNet-18 (ImageNet), BERT-tiny (+ its SST-2 fine-tune), CNN zoo seed 0 (+ one more epoch)."""
import json, sys, copy, torch, torchvision, pandas as pd
sys.path.insert(0, "."); from common import *
guard(); dev = "mps"
from theta import WeightSpacePipeline
from safetensors.torch import load_file
from transformers import BertForSequenceClassification
HERE = os.path.dirname(os.path.abspath(__file__))
pipe = WeightSpacePipeline.from_pretrained(THETA, **KW).to(dev)
def de(m, L): return pipe.decode(pipe.encode(m, lape=L, batch_size=8), lape=L, batch_size=8).state_dict
def vec(sd, keys): return torch.cat([sd[k].float().flatten() for k in keys])
def keys_of(m, skip=lambda k: False): return [k for k, v in m.state_dict().items() if v.is_floating_point() and v.numel() and "running_" not in k and not skip(k)]
def stats(m0, m1, L, keys, tag, out):
    a, b = de(m0, L), de(m1, L); d = vec(m1.state_dict(), keys) - vec(m0.state_dict(), keys); y = vec(b, keys) - vec(a, keys)
    r = {"tag": tag, "rel_delta": float(d.norm() / vec(m0.state_dict(), keys).norm()), "gain": float(y.norm() / d.norm()), "cos": float((y @ d) / (y.norm() * d.norm()))}
    out.append(r); print(r, flush=True)
def noisy(m, s, seed):
    m = copy.deepcopy(m); g = torch.Generator().manual_seed(seed)
    with torch.no_grad():
        for k, v in m.state_dict().items():
            if v.is_floating_point() and v.numel() > 1 and "running_" not in k and v.std() > 0: v.add_(torch.randn(v.shape, generator=g) * (s * v.std()))
    return m
out = []
r = torchvision.models.resnet18(); r.load_state_dict(load_file(f"{ROOT}/dl/resnet18-tv/model.safetensors"))
for s in (1e-3, 1e-2, 1e-1):
    stats(r, noisy(r, s, 1), {}, keys_of(r), f"resnet18 gaussian {s}", out)
torch.manual_seed(0); b = BertForSequenceClassification.from_pretrained(f"{ROOT}/dl/bert-tiny", num_labels=2); skip = lambda k: k.startswith("classifier")
for s in (1e-3, 1e-2, 1e-1): stats(b, noisy(b, s, 1), {}, keys_of(b, skip), f"bert-tiny gaussian {s}", out)
# real fine-tune of BERT-tiny on SST-2 (8000 examples, 1 epoch), classifier included in the model but excluded from the delta
from transformers import BertTokenizerFast
tok = BertTokenizerFast(f"{ROOT}/dl/bert-tiny/vocab.txt", do_lower_case=True)
d = pd.read_parquet(f"{ROOT}/data/glue/sst2/train-00000-of-00001.parquet").iloc[:8000]
e = tok(list(d["sentence"]), padding="max_length", truncation=True, max_length=64, return_tensors="pt"); ids, am, y = e["input_ids"].to(dev), e["attention_mask"].to(dev), torch.tensor(d["label"].values).to(dev)
ft = copy.deepcopy(b).to(dev).train(); opt = torch.optim.AdamW(ft.parameters(), lr=5e-5); g = torch.Generator().manual_seed(1)
p = torch.randperm(8000, generator=g).to(dev)
for i in range(0, 8000, 32):
    bt = p[i:i + 32]; opt.zero_grad(); F.cross_entropy(ft(input_ids=ids[bt], attention_mask=am[bt]).logits, y[bt]).backward(); opt.step()
ft = ft.cpu().eval(); stats(b, ft, {}, keys_of(b, skip), "bert-tiny SST-2 fine-tune (1 epoch, lr 5e-5)", out)
# CNN zoo, seed 0 and one more epoch (lr 1e-4), LAPE borrowed
tr, te = data(dev); A = CNN(); A.load_state_dict(torch.load(f"{ROOT}/zoo/cnn_s0.pt")); L = lape_for(pipe, A)
A2 = train(copy.deepcopy(A).to(dev), tr, 1, 1e-4, 7, dev).cpu(); stats(A, A2, L, keys_of(A), "cnn zoo seed 0, one more epoch (lr 1e-4)", out)
for s in (1e-2, 1e-1): stats(A, noisy(A, s, 1), L, keys_of(A), f"cnn gaussian {s}", out)
json.dump(out, open(HERE + "/../results/exp7" + TAG + ".json", "w"), indent=1)
