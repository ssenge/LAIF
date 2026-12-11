"""Latent optimisation vs Adam on the 14,666-weight CIFAR-10 CNN (C10-16: 3 conv 16/32/32, GAP, linear). Shared helpers + Adam sweep."""
import json, sys, time, torch
sys.path.insert(0, "."); from common import *
from torch.func import functional_call
import torch.nn as nn, torch.nn.functional as F
HERE = os.path.dirname(os.path.abspath(__file__))
class C16(nn.Module):
    def __init__(s):
        super().__init__(); s.c1 = nn.Conv2d(3, 16, 3, padding=1); s.c2 = nn.Conv2d(16, 32, 3, padding=1); s.c3 = nn.Conv2d(32, 32, 3, padding=1); s.fc = nn.Linear(32, 10)
    def forward(s, x): return s.fc(F.relu(s.c3(F.relu(s.c2(F.relu(s.c1(x)))))).mean((2, 3)))
def init_w(seed):
    torch.manual_seed(seed); m = C16(); return m, torch.cat([p.detach().flatten() for p in m.state_dict().values()])
def unflat(m, w):
    out, i = {}, 0
    for k, v in m.state_dict().items(): out[k] = w[i:i + v.numel()].view_as(v); i += v.numel()
    return out
@torch.no_grad()
def test_acc(m, w, te):
    p = unflat(m, w); X, Y = te
    return float(sum((functional_call(m, p, (X[i:i + 2500],)).argmax(1) == Y[i:i + 2500]).sum() for i in range(0, len(X), 2500))) / len(X)
def batches(n, bs, seed):
    g = torch.Generator().manual_seed(seed)
    while True:
        p = torch.randperm(n, generator=g)
        for i in range(0, n - bs + 1, bs): yield p[i:i + bs]
def run(m, w0, params, tr, te, seed, steps, target, step_fn, eval_every=25):
    """params: list of leaf tensors; step_fn(): returns weight vector given current params (differentiable). Returns steps-to-target and time."""
    X, Y = tr; it = batches(len(X), 128, seed); opt = params["opt"]; hist = []; t0 = time.time(); hit = None
    for s in range(1, steps + 1):
        b = next(it).to(X.device); w = step_fn(s)
        loss = F.cross_entropy(functional_call(m, unflat(m, w), (X[b],)), Y[b]); opt.zero_grad(); loss.backward(); opt.step()
        if s % eval_every == 0:
            with torch.no_grad(): a = test_acc(m, step_fn(s, final=True), te)
            hist.append((s, a))
            if hit is None and a >= target: hit = s; break
    return {"hit": hit, "sec": time.time() - t0, "steps_run": s, "final": hist[-1][1] if hist else None, "best": max(a for _, a in hist) if hist else None}
