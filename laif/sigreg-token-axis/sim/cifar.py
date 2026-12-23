"""Masked latent prediction on CIFAR-10 with SIGReg within each image (W), across the batch per position (B), or both (WB).
usage: cifar.py --arm W|B|WB --pos sincos|learned --seed 0 [--lam 0.1] [--steps 4000] --out runs.jsonl
       cifar.py --time           100 steps, prints seconds only      |      cifar.py --check    self-checks on the CPU, no data needed
runs.jsonl: one line per run; Pu, Iu (Ph, Ih) = share of the variance of the projected (encoder) tokens explained by position, by the image; acc = linear probe; dense = patch probe; W, B = statistics over their null mean."""
import argparse, json, pickle, sys, tarfile, time
import torch
from torch import nn
import torch.nn.functional as F

p = argparse.ArgumentParser()
p.add_argument('--arm', default='W', choices=['W', 'B', 'WB']); p.add_argument('--pos', default='sincos', choices=['sincos', 'learned'])
p.add_argument('--seed', type=int, default=0); p.add_argument('--lam', type=float, default=.1); p.add_argument('--steps', type=int, default=4000)
p.add_argument('--out', default='runs.jsonl'); p.add_argument('--dev', default='mps'); p.add_argument('--data', default='cifar-10-python.tar.gz'); p.add_argument('--time', action='store_true'); p.add_argument('--check', action='store_true')
D, T, G, K, B, N = 192, 64, 8, 64, 256, 64                       # width, tokens, grid side, projector output, batch, group size of the statistic
t = torch.linspace(0, 5, 17); w = torch.full((17,), 2 * float(t[1])); w[[0, -1]] /= 2; phi = torch.exp(-t * t / 2); w = w * phi   # even integrand: half line, twice
NULL = float((w * (1 - phi ** 2)).sum())                          # mean of the statistic for independent normal tokens, any group size


def sincos2d():
    q = torch.arange(G).float(); f = 1e4 ** (-torch.arange(D // 4).float() / (D // 4)); e = torch.cat([torch.sin(q[:, None] * f), torch.cos(q[:, None] * f)], 1)
    return torch.cat([e[:, None].expand(G, G, D // 2), e[None].expand(G, G, D // 2)], 2).reshape(T, D)


def blocks(n): return nn.TransformerEncoder(nn.TransformerEncoderLayer(D, 3, 4 * D, 0., 'gelu', batch_first=True, norm_first=True), n, enable_nested_tensor=False)


class Net(nn.Module):
    def __init__(s, pos):
        super().__init__()
        s.emb = nn.Conv2d(3, D, 4, 4); s.pos = nn.Parameter(sincos2d(), requires_grad=False) if pos == 'sincos' else nn.Parameter(.02 * torch.randn(T, D))
        s.f = blocks(6); s.ln = nn.LayerNorm(D); s.p1 = nn.Linear(D, 512); s.bn = nn.BatchNorm1d(512); s.p2 = nn.Linear(512, K)
        s.pin = nn.Linear(D, D); s.mask = nn.Parameter(.02 * torch.randn(D)); s.ppos = nn.Parameter(sincos2d(), requires_grad=False)
        s.g = blocks(2); s.pout = nn.Sequential(nn.LayerNorm(D), nn.Linear(D, K))

    def run(s, f, z):                                             # transformer blocks in bfloat16 on the GPU, everything else in float32
        with torch.autocast(z.device.type, torch.bfloat16, enabled=z.device.type == 'mps'): r = f(z)
        return r.float()

    def enc(s, x, idx=None):
        z = s.emb(x).flatten(2).transpose(1, 2) + s.pos
        return s.ln(s.run(s.f, z if idx is None else z.gather(1, idx[..., None].expand(-1, -1, D))))

    def proj(s, h): return s.p2(F.gelu(s.bn(s.p1(h).flatten(0, 1)))).view(*h.shape[:2], K)

    def forward(s, x, perm):
        c, m = perm[:, :T // 2], perm[:, T // 2:]; h = s.enc(x); u = s.proj(h)
        q = torch.cat([s.pin(s.enc(x, c)) + s.ppos[c], s.mask + s.ppos[m]], 1)
        return h, u, F.mse_loss(s.pout(s.run(s.g, q)[:, T // 2:]), u.gather(1, m[..., None].expand(-1, -1, K)))


class Ep(torch.autograd.Function):
    """ep with its gradient in closed form (autograd would compute every sine and cosine twice); equality is tested in check()."""
    @staticmethod
    def forward(ctx, y):
        v, W = t.to(y.device), w.to(y.device); a = y[..., None] * v; c, s = a.cos(), a.sin(); C, S = c.mean(0) - phi.to(y.device), s.mean(0)
        ctx.save_for_backward(((c * (S * W * v) - s * (C * W * v)).sum(-1)) * (2 / C[..., 0].numel())); return (len(y) * (C ** 2 + S ** 2) @ W).mean()
    @staticmethod
    def backward(ctx, g): return g * ctx.saved_tensors[0]


def ep_plain(y):
    """y: group members x groups x directions; n times the weighted squared distance to the normal characteristic function, averaged over the rest."""
    a = y[..., None] * t.to(y.device); f = phi.to(y.device)
    return (len(y) * ((a.cos().mean(0) - f) ** 2 + a.sin().mean(0) ** 2) @ w.to(y.device)).mean()


ep = Ep.apply


def stats(u, A, split, arm='WB'):
    """W and B statistic; both use the same number of groups of N tokens (equal strength)."""
    y = u @ A; W = ep(y.transpose(0, 1)) if 'W' in arm else 0.    # tokens x images x directions; an untrained statistic is skipped (0) in training steps
    return W, 0. if 'B' not in arm else ep(y[split].reshape(N, -1, y.shape[-1]))            # split = random order of the images: N images x (parts * positions) x directions


def shares(z):
    c = z - z.mean((0, 1)); v = c.pow(2).sum(-1).mean(); return float(c.mean(0).pow(2).sum(-1).mean() / v), float(c.mean(1).pow(2).sum(-1).mean() / v)


def dense(hf, xf, ht, xt):
    """R2 of a ridge map from one token to the pixels of its own patch, target without its image mean and its position mean: 0 for position maps, for tokens constant in the image, and for sums of both."""
    q = lambda x: F.unfold(x, 4, stride=4).transpose(1, 2).double(); a, b = q(xf), q(xt); a, b = a - a.mean(1, True), b - b.mean(1, True); m = a.mean(0); a, b = (a - m).flatten(0, 1), (b - m).flatten(0, 1)
    f, g = hf.double().flatten(0, 1), ht.double().flatten(0, 1); mu, sd = f.mean(0), f.std(0) + 1e-8; f, g = (f - mu) / sd, (g - mu) / sd
    C = torch.linalg.solve(f.T @ f + 1e-3 * len(f) * torch.eye(D).double(), f.T @ a); return float(1 - (b - g @ C).pow(2).sum() / b.pow(2).sum())


def check():
    torch.manual_seed(0); y = torch.randn(64, 9, 5) * 1.3 + .2; y1, y2 = y.clone().requires_grad_(), y.clone().requires_grad_(); e1, e2 = ep(y1), ep_plain(y2); e1.backward(); e2.backward()
    assert torch.allclose(e1, e2) and torch.allclose(y1.grad, y2.grad, rtol=1e-3, atol=1e-6), 'closed-form gradient'
    A = F.normalize(torch.randn(K, 64), dim=0); sp = torch.randperm(B)
    z = torch.randn(B, T, K); a, b = map(float, stats(z, A, sp)); assert abs(a / NULL - 1) < .1 and abs(b / NULL - 1) < .1, (a, b, NULL)
    m = torch.randn(1, T, K).expand(B, T, K); a, b = map(float, stats(m, A, sp)); assert a < 2 * NULL and b > 10 * NULL, (a, b); assert shares(m)[0] > .99
    v = torch.randn(B, 1, K).expand(B, T, K); a2, b2 = map(float, stats(v, A, sp)); assert a2 > 10 * NULL and b2 < 2 * NULL, (a2, b2); assert shares(v)[1] > .99
    assert abs(b / a2 - 1) < .2, (b, a2)                          # equal strength: the same penalty for the mirror-image collapse
    y = z @ A; i, q = sp[5], 7; assert torch.equal(y[sp].reshape(N, -1, 64)[5 // (B // N), (5 % (B // N)) * T + q], y[i, q])       # a group mixes images, never positions
    x = torch.randn(300, 3, 32, 32); E = torch.randn(48, D); own = F.unfold(x, 4, stride=4).transpose(1, 2) @ E; cst = own.mean(1, True).expand_as(own); mp = torch.randn(1, T, D).expand_as(own)
    r = [dense(k[:200], x[:200], k[200:], x[200:]) for k in (own, cst, mp, cst + mp)]; assert r[0] > .9 and max(abs(v) for v in r[1:]) < .05, r
    n = Net('sincos'); x = torch.randn(4, 3, 32, 32); pm = torch.rand(4, T).argsort(1); h, u, l = n(x, pm); l.backward(); assert h.shape == (4, T, D) and u.shape == (4, T, K)
    n.eval(); c = pm[:, :32]; r = x.clone(); bad = [(int(j) // G, int(j) % G) for j in pm[0, 32:]]                                  # the context branch never sees masked patches
    for i, j in bad: r[0, :, 4 * i:4 * i + 4, 4 * j:4 * j + 4] = 9.
    assert torch.allclose(n.enc(x, c)[0], n.enc(r, c)[0], atol=1e-5) and not torch.allclose(n.enc(x)[0], n.enc(r)[0], atol=1e-2)
    print('cifar.py: all checks passed; null %.3f, position map W %.2f B %.1f, constant in the image W %.1f B %.2f' % (NULL, a, b, a2, b2))


def load():
    f = tarfile.open(p.parse_args().data); g = lambda n: pickle.loads(f.extractfile('cifar-10-batches-py/' + n).read(), encoding='bytes')
    L = [g(f'data_batch_{i}') for i in range(1, 6)] + [g('test_batch')]; X = torch.cat([torch.tensor(d[b'data']) for d in L]).view(-1, 3, 32, 32).float() / 255
    m = torch.tensor([.4914, .4822, .4465]).view(1, 3, 1, 1); s = torch.tensor([.247, .2435, .2616]).view(1, 3, 1, 1); Y = torch.cat([torch.tensor(d[b'labels']) for d in L]); return (X - m) / s, Y


def main(a):
    torch.set_num_threads(1); X, Y = load(); torch.manual_seed(a.seed); n = Net(a.pos).to(a.dev); g = torch.Generator().manual_seed(1000 + a.seed)   # one CPU stream for data, masks, directions
    par = [q for q in n.parameters() if q.requires_grad]; o = torch.optim.AdamW(par, 1e-3, weight_decay=.05); log = []; t0 = time.time()
    lr = lambda i: 1e-3 * min((i + 1) / 200, .5 * (1 + torch.cos(torch.tensor(3.141592653589793 * i / a.steps)).item()))

    @torch.no_grad()
    def measure(i):
        n.eval(); H = lambda Z: torch.cat([n.enc(z.to(a.dev)) for z in Z.split(500)]); mean = lambda Z: torch.cat([n.enc(z.to(a.dev)).mean(1).cpu() for z in Z.split(500)]).double()
        h = H(X[50000:52000]); dn = dense(H(X[:2000]).cpu(), X[:2000], h.cpu(), X[50000:52000]); n.train(); bn = n.bn.momentum; n.bn.momentum = 0.; u = torch.cat([n.proj(k) for k in h.split(250)]); n.bn.momentum = bn     # projector as in training (batch statistics)
        e = torch.Generator().manual_seed(7); A = F.normalize(torch.randn(K, 256, generator=e), dim=0).to(a.dev); W, Bs = stats(u[:B], A, torch.randperm(B, generator=e).to(a.dev))
        pred = n(X[50000:50000 + B].to(a.dev), torch.rand(B, T, generator=e).argsort(1).to(a.dev))[2]; n.eval()
        f, s = mean(X[:10000]), mean(X[50000:]); mu, sd = f.mean(0), f.std(0) + 1e-8; f, s = (f - mu) / sd, (s - mu) / sd; O = F.one_hot(Y[:10000], 10).double(); O0 = O.mean(0)
        C = torch.linalg.solve(f.T @ f + 1e-3 * len(f) * torch.eye(D).double(), f.T @ (O - O0)); acc = float(((s @ C + O0).argmax(1) == Y[50000:]).double().mean())
        Pu, Iu = shares(u); Ph, Ih = shares(h); n.train()
        log.append(dict(step=i, acc=acc, dense=dn, Pu=Pu, Ph=Ph, Iu=Iu, Ih=Ih, pred=float(pred), W=float(W) / NULL, B=float(Bs) / NULL, var=float(u.var()), min=(time.time() - t0) / 60)); print(log[-1], flush=True)

    marks = {0, 250, 1000, a.steps} if not a.time else set(); n.train()
    for i in range(100 if a.time else a.steps + 1):
        if i in marks: measure(i)
        if i == a.steps: break
        j = torch.randint(50000, (B,), generator=g); x = X[j]; flip = torch.rand(B, generator=g) < .5; x[flip] = x[flip].flip(3)
        dy, dx = torch.randint(9, (2, B), generator=g); x = F.pad(x, (4,) * 4); r = torch.arange(32); x = x[torch.arange(B)[:, None, None], :, (dy[:, None] + r)[:, :, None], (dx[:, None] + r)[:, None]].permute(0, 3, 1, 2)
        perm = torch.rand(B, T, generator=g).argsort(1); A = F.normalize(torch.randn(K, 256, generator=g), dim=0); sp = torch.randperm(B, generator=g)
        for q in o.param_groups: q['lr'] = lr(i)
        _, u, pred = n(x.to(a.dev), perm.to(a.dev)); W, Bs = stats(u, A.to(a.dev), sp.to(a.dev), a.arm); l = pred + a.lam * {'W': W, 'B': Bs, 'WB': (W + Bs) / 2}[a.arm]
        o.zero_grad(); l.backward(); o.step()
        if i % 200 == 0 and not a.time: assert torch.isfinite(l), 'loss not finite'; print(f'step {i} pred {pred.item():.4f} W {float(W) / NULL:.3f} B {float(Bs) / NULL:.3f}', flush=True)
    if a.time: l.item(); print('100 steps: %.1f s' % (time.time() - t0)); return
    open(a.out, 'a').write(json.dumps(vars(a) | {'log': log}) + '\n')


if __name__ == '__main__':
    a = p.parse_args(); check() if a.check else main(a)
