"""Learned against fixed random delays on the Spiking Heidelberg Digits, sparse network of arXiv 2306.17670.

Two hidden layers of 256 LIF neurons, ten incoming synapses per neuron, one delay of 0 to 240 ms per synapse.
After every epoch the accuracy is measured on two held-out training speakers and on the official test file.

  python train.py run learned 0      one run, appends one JSON line to results.jsonl
  python train.py time               seconds per epoch, no accuracy
  python train.py check              self-checks
"""
import json
import math
import os
import resource
import subprocess
import sys
import time

import torch

torch.set_num_threads(1)
import torch.nn.functional as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "shd", "sim"))
import shd_data

EPOCHS, BATCH, HIDDEN, FAN, CLASSES = 150, 256, 256, 10, 20
CHANNELS, DT, D = 140, 0.01, 25          # 700 channels summed in groups of 5; 10 ms steps; 25 delay positions
DECAY = 1 - 1 / 1.005                    # tau = 10.05 ms
DROPOUT, LR_W, LR_P, WD = 0.4, 1e-3, 0.1, 1e-5
SIG0, SIG_EPOCHS = 12.0, EPOCHS // 4     # kernel width falls from 12 + 0.27 to 0.23 + 0.27 steps
PAIRS = [(0, 1), (2, 3), (6, 7), (8, 9), (10, 11)]
MAX_GB = 8


class Spike(torch.autograd.Function):
    """Heaviside step with the arctan surrogate gradient, alpha = 5."""

    @staticmethod
    def forward(ctx, x):
        ctx.save_for_backward(x)
        return (x >= 0).float()

    @staticmethod
    def backward(ctx, g):
        x, = ctx.saved_tensors
        return g * 2.5 / (1 + (math.pi * 2.5 * x) ** 2)


def lif(x, fire=True):
    """x: (time, batch, neurons). Spikes, or the potential of the readout neurons."""
    v, out = torch.zeros_like(x[0]), []
    for xt in x:
        v = v * DECAY + xt
        if fire:
            s = Spike.apply(v - 1.0)
            v = v * (1 - s.detach())
            out.append(s)
        else:
            out.append(v)
    return torch.stack(out)


class Delays(torch.nn.Module):
    """Every neuron reads FAN inputs, each through one weight and one delay (kernel over D time steps)."""

    def __init__(self, n_in, n_out, learned):
        super().__init__()
        self.n_in = n_in
        self.register_buffer("idx", torch.stack([torch.randperm(n_in)[:FAN] for _ in range(n_out)]))
        bound = math.sqrt(6 / n_in)
        self.w = torch.nn.Parameter(torch.rand(n_out, FAN) * 2 * bound - bound)
        p = (torch.rand(n_out, FAN) * D - 13).clamp(-12, 12)
        self.p = torch.nn.Parameter(p if learned else p.round(), requires_grad=learned)

    def forward(self, x, sig):
        pos = torch.arange(D, dtype=torch.float32) - D // 2
        if sig is None:                                # one delay per synapse, rounded to a time step
            k = (pos == self.p.detach().round().clamp(-12, 12)[..., None]).float()
        else:
            k = torch.exp(-0.5 * ((pos - self.p[..., None]) / (sig + 0.27)) ** 2)
            k = k / (k.sum(-1, keepdim=True) + 1e-7)
        k = torch.zeros(len(self.idx), self.n_in, D).scatter(1, self.idx[..., None].expand(-1, -1, D), k * self.w[..., None])
        steps, (_, n_batch, _) = len(x) + (D - 1) // 2, x.shape
        x = F.pad(x, (0, 0, 0, 0, D - 1, (D - 1) // 2)).flatten(0, 1)       # one matrix product per delay
        out = sum(x[i * n_batch:(i + steps) * n_batch] @ k[:, :, i].T for i in range(D))
        return out.view(steps, n_batch, -1)


class Net(torch.nn.Module):
    def __init__(self, learned):
        super().__init__()
        sizes = [CHANNELS, HIDDEN, HIDDEN, CLASSES]
        self.layers = torch.nn.ModuleList(Delays(a, b, learned) for a, b in zip(sizes, sizes[1:]))
        self.norms = torch.nn.ModuleList(torch.nn.BatchNorm1d(HIDDEN) for _ in range(2))

    def forward(self, x, sig):
        for layer, norm in zip(self.layers, self.norms):
            x = layer(x, sig)
            x = lif(norm(x.flatten(0, 1)).view_as(x))
            x = x * F.dropout(torch.ones_like(x[0]), DROPOUT, self.training)      # one mask for all time steps
        return lif(self.layers[-1](x, sig), fire=False).softmax(2).sum(0)


def load(part):
    times, units, y, spk = shd_data.load(part)
    xs = []
    for t, u in zip(times, units):
        b = torch.from_numpy((t / DT).astype("int64"))
        x = torch.zeros(int(b.max()) + 1, CHANNELS)
        x.index_put_((b, torch.from_numpy(u) // 5), torch.ones(len(b)), accumulate=True)
        xs.append(x)
    return xs, torch.from_numpy(y).long(), torch.from_numpy(spk).long()


def batch(xs, idx):
    return torch.nn.utils.rnn.pad_sequence([xs[i] for i in idx])


def accuracy(net, xs, y, idx):
    net.eval()
    with torch.no_grad():
        ok = sum((net(batch(xs, b), None).argmax(1) == y[b]).sum().item() for b in idx.split(BATCH))
    net.train()
    return ok / len(idx)


def wait_for_power():
    while "Battery Power" in subprocess.run(["pmset", "-g", "batt"], capture_output=True, text=True).stdout:
        time.sleep(60)
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > MAX_GB * 1e9:
        sys.exit("memory cap reached")


def setup(learned, seed):
    torch.manual_seed(seed)
    net = Net(learned)
    bn = [p for m in net.norms for p in m.parameters()]
    opts = [torch.optim.Adam([{"params": [m.w for m in net.layers], "weight_decay": WD}, {"params": bn}], lr=LR_W)]
    scheds = [torch.optim.lr_scheduler.OneCycleLR(opts[0], max_lr=5 * LR_W, total_steps=EPOCHS)]
    if learned:
        opts.append(torch.optim.Adam([m.p for m in net.layers], lr=LR_P))
        scheds.append(torch.optim.lr_scheduler.CosineAnnealingLR(opts[1], T_max=EPOCHS))
    return net, opts, scheds


def train_step(net, opts, x, y, sig):
    for o in opts:
        o.zero_grad()
    F.cross_entropy(net(x, sig), y).backward()
    for o in opts:
        o.step()
    with torch.no_grad():
        for m in net.layers:
            m.p.clamp_(-12, 12)


def run(arm, seed):
    learned, t0 = {"learned": True, "fixed": False}[arm], time.time()
    xs, y, spk = load("train")
    xt, yt, _ = load("test")
    val = torch.isin(spk, torch.tensor(PAIRS[seed % len(PAIRS)]))
    tr, va, te = (~val).nonzero()[:, 0], val.nonzero()[:, 0], torch.arange(len(xt))
    net, opts, scheds = setup(learned, seed)
    order = torch.Generator().manual_seed(1000 + seed)          # same order of the recordings in both arms
    sig, acc_val, acc_test = SIG0 if learned else None, [], []
    for epoch in range(EPOCHS):
        for b in tr[torch.randperm(len(tr), generator=order)].split(BATCH):
            wait_for_power()
            train_step(net, opts, batch(xs, b), y[b], sig)
        for s in scheds:
            s.step()
        if learned and epoch < SIG_EPOCHS:
            sig *= (0.23 / SIG0) ** (1 / SIG_EPOCHS)
        acc_val.append(accuracy(net, xs, y, va))
        acc_test.append(accuracy(net, xt, yt, te))
    with open(os.path.join(HERE, "results.jsonl"), "a") as f:
        f.write(json.dumps({"arm": arm, "seed": seed, "held_out": PAIRS[seed % len(PAIRS)], "val": acc_val,
                            "test": acc_test, "seconds": round(time.time() - t0)}) + "\n")


def timing():
    xs, y, _ = load("train")
    for learned in (True, False):
        net, opts, _ = setup(learned, 0)
        idx, ts = torch.randperm(len(xs)).split(BATCH), []
        for b in idx[:6]:
            t = time.time()
            train_step(net, opts, batch(xs, b), y[b], SIG0 if learned else None)
            ts.append(time.time() - t)
        t = time.time()
        net.eval()
        with torch.no_grad():
            net(batch(xs, idx[7]), None)
        ev, tr = time.time() - t, sorted(ts)[3]
        print(f"learned={learned} step {tr:.2f} s, eval batch {ev:.2f} s, epoch about {26 * tr + 16 * ev:.0f} s, "
              f"run about {EPOCHS * (26 * tr + 16 * ev) / 3600:.2f} h, "
              f"memory {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e9:.1f} GB")


def check():
    torch.manual_seed(0)
    m = Delays(5 * FAN, 3, True)
    x = (torch.rand(40, 2, 5 * FAN) < 0.3).float()
    out, p = m(x, None), m.p.detach().round().long()
    assert out.shape == (40 + 12, 2, 3)                          # causal: delays 12 - p between 0 and 24 steps
    for t in range(52):
        for i in range(3):
            want = sum(m.w[i, j] * (x[t - 12 + p[i, j], :, m.idx[i, j]] if 0 <= t - 12 + p[i, j] < 40 else 0) for j in range(FAN))
            assert torch.allclose(out[t, :, i], want + torch.zeros(2), atol=1e-5)
    v = lif(torch.tensor([0.9, 0.2, 1.0, 0.5]).view(4, 1, 1)).flatten().tolist()
    assert v == [0.0, 0.0, 1.0, 0.0]
    m(x, 1.0).pow(2).sum().backward()
    assert m.p.grad.abs().max() > 0 and m.w.grad.abs().max() > 0
    a, b = setup(True, 3)[0], setup(False, 3)[0]
    assert all(torch.equal(u.idx, v.idx) and torch.equal(u.w, v.w) and torch.equal(u.p.round(), v.p) for u, v in zip(a.layers, b.layers))
    print("checks passed")


if __name__ == "__main__":
    {"run": lambda: run(sys.argv[2], int(sys.argv[3])), "time": timing, "check": check}[sys.argv[1]]()
