"""make_table.py <mazes> <seed> <out.pt>: table of local situations from single loops of the written network. For every situation (flags of a cell and of
its four neighbours) up to CAP random examples: the states of the cell and of the cells its four heads read, and the next state of the cell.
Used: CAP=8 python make_table.py 3000 9 table.pt   and, as held-out table, CAP=8 python make_table.py 100 8 held_out.pt"""
import sys, os, random, time, torch, numpy as np
import maze_net as T
torch.set_num_threads(1); n, N, CAP = 30, 900, int(os.environ.get("CAP", 24)); M, seed, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
W = T.load_written(); tgt = T.aux_table(W, n); gen = np.random.default_rng(seed); rng = random.Random(seed); 
def situation(a):
    """All flags 0/1 that any cell can have (numbers 0 and 4..14) of the cell and of its four neighbours; 4095 if a head reads the cell itself."""
    f = torch.cat([a[..., :1], a[..., 4:15]], -1); assert a[..., 15:].abs().max() == 0 and f.max() <= 1 and f.min() >= 0
    k = (f.long() * 2 ** torch.arange(12)).sum(-1); out = k
    for t in tgt: out = out * 4096 + torch.where(t == torch.arange(N), 4095, k[:, t])
    return out

def wide(rng):
    """Every cell, also on the border, is a wall with a probability between 0.1 and 0.5, or a corridor maze of maze_net.py with a random share
    of the walls removed; start and goal are random connected cells, one random pair or, with probability 1/2 per attempt, the farthest of 40."""
    while True:
        if rng.random() < 0.6: p = rng.uniform(0.1, 0.5); w = np.array([rng.random() < p for _ in range(N)]).reshape(n, n)
        else: p = rng.uniform(0, 0.6); w = (T.make_mazes(1, n, rng)[0][0].reshape(n, n) == 0) & (np.array([rng.random() >= p for _ in range(N)]).reshape(n, n))
        free = [tuple(c) for c in np.argwhere(~w)]; best = None
        for _ in range(40 if rng.random() < 0.5 else 1):
            a = rng.choice(free); D = T.bfs(w, a); b = rng.choice(free)
            if b != a and b in D and (best is None or D[b] > best[0]): best = (D[b], a, b)
        if best:
            x = np.where(w, 0, 1); x[best[1]], x[best[2]] = 2, 3; return x.reshape(-1)
seen, rows, t0 = {}, {}, time.time(); new = []
for i in range(M):
    x = wide(rng); _, L, tr = T.wrun(W, torch.tensor(x)[None], n, keep=True); tr = torch.stack([t[0] for t in tr]); a = 0
    k = situation(tr[:L]).numpy().ravel(); q = gen.permutation(len(k)); ks = k[q]; o = np.argsort(ks, kind="stable"); ks = ks[o]
    st = np.flatnonzero(np.r_[True, ks[1:] != ks[:-1]]); en = np.r_[st[1:], len(ks)]
    for s, e in zip(st, en):
        v = int(ks[s]); c = seen.get(v, 0); a += c == 0; seen[v] = c + 1; R = rows.setdefault(v, [])
        for j in q[o[s:min(e, s + 3)]]:  # at most 3 examples per maze; replaced at random once the situation is full
            t, z = divmod(int(j), N); item = torch.cat([tr[t, z][None], tr[t, tgt[:, z]], tr[t + 1, z][None]]).to(torch.int16)
            if len(R) < CAP: R.append(item)
            elif gen.random() < CAP / (3 * seen[v]): R[gen.integers(CAP)] = item
    new.append(a)
    if (i + 1) % 50 == 0: print(i + 1, "mazes", len(seen), "situations, new per maze lately", np.mean(new[-50:]), f"{time.time() - t0:.0f} s", flush=True)
X = torch.stack([r for R in rows.values() for r in R]); sid = torch.tensor([i for i, R in enumerate(rows.values()) for _ in R])
torch.save({"X": X, "sid": sid, "mazes": torch.tensor(list(seen.values()))}, out); print("rows", tuple(X.shape), "situations", len(rows))
