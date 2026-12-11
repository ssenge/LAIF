"""6: does Theta reconstruct checkpoints of its own training collection more faithfully than slightly perturbed or re-initialised copies?
Models: bert-tiny (L2 H128) and torchvision ResNet-18 (ImageNet), real LAPE from the store. Perturbation: Gaussian noise with std = s * (std of the tensor)."""
import json, sys, torch, torchvision
sys.path.insert(0, "."); from common import *
guard(); dev = "mps"
from theta import WeightSpacePipeline
from safetensors.torch import load_file
from transformers import BertForSequenceClassification
HERE = os.path.dirname(os.path.abspath(__file__))
pipe = WeightSpacePipeline.from_pretrained(THETA, **KW).to(dev); store = pipe.lape_resolver.store
def models():
    torch.manual_seed(0)
    b = BertForSequenceClassification.from_pretrained(f"{ROOT}/dl/bert-tiny", num_labels=2)
    r = torchvision.models.resnet18(); r.load_state_dict(load_file(f"{ROOT}/dl/resnet18-tv/model.safetensors"))
    return {"bert-tiny": (b, lambda k: k.startswith("classifier")), "resnet18-imagenet": (r, lambda k: False)}
def roundtrip(m):
    sd = {k: v.detach().cpu().clone() for k, v in m.state_dict().items()}
    e = pipe.encode(m if isinstance(m, torch.nn.Module) else m, lape={}, batch_size=8) if False else None
    return sd
def rt(m, L):
    e = pipe.encode(m, lape=L, batch_size=8); return pipe.decode(e, lape=L, batch_size=8).state_dict
def lape_of(m):
    miss = [f"name: {k}, shape: {tuple(v.shape)}" for k, v in m.state_dict().items() if v.is_floating_point() and v.numel() and f"name: {k}, shape: {tuple(v.shape)}" not in store.index]
    assert not miss, miss[:3]; return {}
def perturb(m, s, seed):
    import copy; m = copy.deepcopy(m); g = torch.Generator().manual_seed(seed)
    with torch.no_grad():
        for k, v in m.state_dict().items():
            if v.is_floating_point() and v.numel() > 1 and "running_" not in k and v.std() > 0: v.add_(torch.randn(v.shape, generator=g) * (s * v.std()))
    return m
def err(a, b, skip):
    num = sum(((a[k].float() - b[k].float()) ** 2).sum() for k in a if a[k].is_floating_point() and a[k].numel() and not skip(k) and "running_" not in k)
    den = sum((b[k].float() ** 2).sum() for k in a if a[k].is_floating_point() and a[k].numel() and not skip(k) and "running_" not in k)
    return float((num / den) ** .5)
out = {}
for name, (m, skip) in models().items():
    lape_of(m); orig = {k: v.detach().cpu().clone() for k, v in m.state_dict().items()}; rows = []
    for s in (0.0, 1e-3, 1e-2, 3e-2, 1e-1):
        for seed in ((0,) if s == 0 else (1, 2, 3)):
            mp = perturb(m, s, seed) if s > 0 else m; inp = {k: v.detach().cpu() for k, v in mp.state_dict().items()}
            d = rt(mp, {})
            rows.append({"noise": s, "seed": seed, "err_vs_input": err(d, inp, skip), "err_vs_original": err(d, orig, skip), "input_vs_original": err(inp, orig, skip)})
            print(name, rows[-1], flush=True)
    import copy; mr = copy.deepcopy(m)
    torch.manual_seed(5)
    for mod in mr.modules():
        if isinstance(mod, (torch.nn.Linear, torch.nn.Conv2d)): torch.nn.init.kaiming_normal_(mod.weight) if isinstance(mod, torch.nn.Conv2d) else torch.nn.init.normal_(mod.weight, std=0.02)
    inp = {k: v.detach().cpu() for k, v in mr.state_dict().items()}; d = rt(mr, {})
    rows.append({"noise": "reinit", "err_vs_input": err(d, inp, skip)}); print(name, rows[-1], flush=True)
    out[name] = rows
json.dump(out, open(HERE + "/../results/exp6" + TAG + ".json", "w"), indent=1)
