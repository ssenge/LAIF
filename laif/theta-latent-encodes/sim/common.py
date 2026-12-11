"""Shared helpers: small CNN, CIFAR-10 loading, training, function-preserving permutation, watchdog."""
import os, time, threading, copy
import numpy as np, torch, torch.nn as nn, torch.nn.functional as F
ROOT = os.environ.get("WS_ROOT", os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "work")))
SIZE = os.environ.get("THETA_SIZE", "200M"); THETA = f"{ROOT}/dl/theta-{SIZE}"
TAG = "" if SIZE == "200M" else "_" + SIZE.replace("bf", "")
KW = {"torch_dtype": __import__("torch").bfloat16, "device_map": "mps"} if os.environ.get("THETA_FP16") else {}

def guard(cap_gb=10, threads=4):
    import psutil
    torch.set_num_threads(threads)
    def w():
        p = psutil.Process()
        while True:
            if p.memory_info().rss > cap_gb * 2**30:
                print("RSS CAP HIT", flush=True); os._exit(9)
            time.sleep(0.5)
    threading.Thread(target=w, daemon=True).start()

class CNN(nn.Module):
    def __init__(s, c=(32, 64, 128), h=256):
        super().__init__()
        s.c1 = nn.Conv2d(3, c[0], 3, padding=1); s.c2 = nn.Conv2d(c[0], c[1], 3, padding=1)
        s.c3 = nn.Conv2d(c[1], c[2], 3, padding=1); s.f1 = nn.Linear(c[2] * 16, h); s.f2 = nn.Linear(h, 10)
    def forward(s, x):
        x = F.max_pool2d(F.relu(s.c1(x)), 2); x = F.max_pool2d(F.relu(s.c2(x)), 2)
        x = F.max_pool2d(F.relu(s.c3(x)), 2)
        return s.f2(F.relu(s.f1(x.flatten(1))))

def data(dev="cpu"):
    """CIFAR-10 from the Hugging Face parquet copy uoft-cs/cifar10, stored under ROOT/data/cifar10-hf."""
    import io, pandas as pd
    from PIL import Image
    def f(split):
        d = pd.read_parquet(f"{ROOT}/data/cifar10-hf/plain_text/{split}-00000-of-00001.parquet")
        X = np.stack([np.array(Image.open(io.BytesIO(r["bytes"])).convert("RGB")) for r in d["img"]])
        return (torch.tensor(X).permute(0, 3, 1, 2).float().div(255).sub(0.5).div(0.25).to(dev), torch.tensor(d["label"].values).to(dev))
    return f("train"), f("test")

def train(m, tr, epochs, lr, seed, dev, bs=128):
    g = torch.Generator().manual_seed(seed); opt = torch.optim.Adam(m.parameters(), lr=lr); X, Y = tr
    for _ in range(epochs):
        idx = torch.randperm(len(X), generator=g).to(dev)
        for i in range(0, len(X), bs):
            b = idx[i:i + bs]; opt.zero_grad(); F.cross_entropy(m(X[b]), Y[b]).backward(); opt.step()
    return m

@torch.no_grad()
def acc(m, te, dev="cpu"):
    m = copy.deepcopy(m).to(dev).eval(); X, Y = te
    return float(sum((m(X[i:i + 1000]).argmax(1) == Y[i:i + 1000]).sum() for i in range(0, len(X), 1000))) / len(X)

@torch.no_grad()
def logits(m, te, dev="cpu", n=2000):
    return copy.deepcopy(m).to(dev).eval()(te[0][:n])

def permute(m, seed):
    """Function-preserving random permutation of hidden units of c1, c2, c3, f1 (returns new CNN)."""
    g = torch.Generator().manual_seed(seed); sd = {k: v.clone() for k, v in m.state_dict().items()}
    p1 = torch.randperm(sd["c1.weight"].shape[0], generator=g); p2 = torch.randperm(sd["c2.weight"].shape[0], generator=g)
    p3 = torch.randperm(sd["c3.weight"].shape[0], generator=g); p4 = torch.randperm(sd["f1.weight"].shape[0], generator=g)
    sd["c1.weight"] = sd["c1.weight"][p1]; sd["c1.bias"] = sd["c1.bias"][p1]
    sd["c2.weight"] = sd["c2.weight"][p2][:, p1]; sd["c2.bias"] = sd["c2.bias"][p2]
    sd["c3.weight"] = sd["c3.weight"][p3][:, p2]; sd["c3.bias"] = sd["c3.bias"][p3]
    k = sd["f1.weight"].shape[1] // len(p3)
    cols = (p3[:, None] * k + torch.arange(k)[None]).reshape(-1)
    sd["f1.weight"] = sd["f1.weight"][p4][:, cols]; sd["f1.bias"] = sd["f1.bias"][p4]
    sd["f2.weight"] = sd["f2.weight"][:, p4]
    out = CNN(); out.load_state_dict(sd); return out

def lape_for(pipe, m):
    """LAPE vectors for a custom net without calling an embedding service: borrow the bundled store vector of a
    store key with the same kind (conv/linear, weight/bias) and exact shape. Same key+shape in two nets gives the same vector."""
    import re
    store = pipe.lape_resolver.store; idx = store.index; out = {}
    for k, v in m.state_dict().items():
        shp = f"shape: {tuple(v.shape)}"; kind = "weight" if k.endswith("weight") else "bias"
        hint = ("conv" if v.ndim == 4 else "fc" if v.ndim == 2 else "")
        cands = sorted(s for s in idx if s.endswith(f"{kind}, {shp}") and (hint in s.lower() or hint == ""))
        if not cands: cands = sorted(s for s in idx if s.endswith(f"{kind}, {shp}"))
        assert cands, f"no store key for {k} {shp}"
        out[k] = store.embeddings[idx[cands[0]]]
    return out

def apply_perms(m, p1, p2, p3, p4):
    """Permute hidden units of c1,c2,c3,f1 by the given index tensors (function preserving)."""
    sd = {k: v.clone() for k, v in m.state_dict().items()}
    sd["c1.weight"] = sd["c1.weight"][p1]; sd["c1.bias"] = sd["c1.bias"][p1]
    sd["c2.weight"] = sd["c2.weight"][p2][:, p1]; sd["c2.bias"] = sd["c2.bias"][p2]
    sd["c3.weight"] = sd["c3.weight"][p3][:, p2]; sd["c3.bias"] = sd["c3.bias"][p3]
    k = sd["f1.weight"].shape[1] // len(p3); cols = (p3[:, None] * k + torch.arange(k)[None]).reshape(-1)
    sd["f1.weight"] = sd["f1.weight"][p4][:, cols]; sd["f1.bias"] = sd["f1.bias"][p4]; sd["f2.weight"] = sd["f2.weight"][:, p4]
    out = CNN(); out.load_state_dict(sd); return out

def canon(m):
    """Reference-free canonical form: sort the units of each layer by the L2 norm of their incoming weights (+bias), descending.
    Norms are invariant under the permutation of the previous layer, so canon(permute(m)) == canon(m) for generic weights."""
    sd = m.state_dict(); ps = []
    prev = None
    for n in ["c1", "c2", "c3", "f1"]:
        w, b = sd[f"{n}.weight"], sd[f"{n}.bias"]
        nr = (w.flatten(1).pow(2).sum(1) + b.pow(2)).sqrt(); ps.append(torch.argsort(nr, descending=True))
    return apply_perms(m, *ps)

def match_to(ref, m, iters=5, seed=0):
    """Git Re-Basin weight matching (coordinate ascent with the Hungarian algorithm) of m onto ref. Returns permuted copy of m."""
    from scipy.optimize import linear_sum_assignment
    names = ["c1", "c2", "c3", "f1"]; n = [ref.state_dict()[f"{a}.weight"].shape[0] for a in names]
    P = [torch.arange(k) for k in n]; g = torch.Generator().manual_seed(seed)
    def view(mm, i, p):                # (rows of layer i, rest) with own rows and incoming cols under current perms p
        return mm
    R = {a: ref.state_dict()[f"{a}.weight"] for a in names}; Rf2 = ref.state_dict()["f2.weight"]
    for _ in range(iters):
        for i in torch.randperm(4, generator=g).tolist():
            cur = apply_perms(m, *P); S = cur.state_dict()
            a = names[i]
            own_r, own_c = R[a].flatten(1), S[f"{a}.weight"].flatten(1)
            C = own_r @ own_c.T + ref.state_dict()[f"{a}.bias"][:, None] * S[f"{a}.bias"][None]
            if i < 3:
                nx = names[i + 1]; Wr, Wc = R[nx], S[f"{nx}.weight"]
                k = Wr.shape[1] // n[i] if nx == "f1" else None
                if nx == "f1":
                    Wr = Wr.reshape(Wr.shape[0], n[i], -1).transpose(0, 1).flatten(1); Wc = Wc.reshape(Wc.shape[0], n[i], -1).transpose(0, 1).flatten(1)
                else:
                    Wr = Wr.transpose(0, 1).flatten(1); Wc = Wc.transpose(0, 1).flatten(1)
            else:
                Wr, Wc = Rf2.T, S["f2.weight"].T
            C = C + Wr @ Wc.T
            r, c = linear_sum_assignment(C.numpy(), maximize=True)
            P[i] = P[i][torch.tensor(c)]   # cur unit r takes cur's unit c  -> compose
    return apply_perms(m, *P)
