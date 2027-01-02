"""The maze transformer of arXiv:2612.41432 (state of 35 numbers per cell, 4 heads of 8, MLP with 86 units, one block repeated, 19,936 weights),
its written weights, a generator for corridor mazes and a check of answers.
weights/written.npz and maze_check are from https://github.com/mbzuai-oryx/LoopedWSP (MIT licence, see LICENSE-LoopedWSP.txt)."""
import math, os
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

HERE = os.path.dirname(os.path.abspath(__file__))
D, NH, DK, DFF, NPOS = 35, 4, 8, 86, 128
CH = "# SGo"
DIRS = ((1, 0), (0, -1), (0, 1), (-1, 0))  # D, L, R, U: the tie rule of the written network and of the dataset


def bfs(g, src):
    n = len(g)
    d, q = {src: 0}, [src]
    for p in q:
        for a, b in DIRS:
            x = (p[0] + a, p[1] + b)
            if 0 <= x[0] < n and 0 <= x[1] < n and not g[x[0]][x[1]] and x not in d:
                d[x] = d[p] + 1
                q.append(x)
    return d


def gen_maze(n, rng, plen=None):
    """Corridor maze: random spanning tree over the odd cells (DFS), n attempts at extra openings, S and G in one component.
    plen=(lo, hi): wanted shortest-path length, dropped after 299 attempts without a fit;
    None: G at least max(1, floor(0.6 x the largest distance from S)) steps from S.
    Returns x (input ids, '# SGo' = 0..4), y (answer ids, BFS with tie rule D<L<R<U), L (path length)."""
    tries = 0
    while True:
        tries += 1
        g = [[1] * n for _ in range(n)]
        g[1][1] = 0
        st = [(1, 1)]
        while st:
            r, c = st[-1]
            nx = [(r + a, c + b) for a, b in ((2, 0), (-2, 0), (0, 2), (0, -2))
                  if 0 < r + a < n - 1 and 0 < c + b < n - 1 and g[r + a][c + b]]
            if not nx:
                st.pop()
                continue
            r2, c2 = rng.choice(nx)
            g[(r + r2) // 2][(c + c2) // 2] = g[r2][c2] = 0
            st.append((r2, c2))
        for _ in range(n):
            g[rng.randrange(1, n - 1)][rng.randrange(1, n - 1)] = 0
        op = [(r, c) for r in range(n) for c in range(n) if not g[r][c]]
        s = rng.choice(op)
        d = bfs(g, s)
        dm = max(d.values())
        lo, hi = plen if (plen and tries < 300) else (max(1, int(0.6 * dm)), dm)
        cand = [p for p, v in d.items() if lo <= v <= hi and v >= 1]
        if cand:
            break
    gc = rng.choice(cand)
    x = np.array([[0 if g[r][c] else 1 for c in range(n)] for r in range(n)], dtype=np.int64)
    x[s], x[gc] = 2, 3
    y = x.copy()
    dg = bfs(g, gc)
    p = s
    while p != gc:
        p = next((p[0] + a, p[1] + b) for a, b in DIRS if dg.get((p[0] + a, p[1] + b)) == dg[p] - 1)
        if p != gc:
            y[p] = 4
    return x.reshape(-1), y.reshape(-1), dg[s]


def make_mazes(count, side, rng, plen=None, exclude=()):
    out, seen = [], set(exclude)
    while len(out) < count:
        m = gen_maze(side, rng, plen)
        if m[0].tobytes() not in seen:
            seen.add(m[0].tobytes())
            out.append(m)
    return out


def load_written():
    z = np.load(os.path.join(HERE, "weights", "written.npz"))
    W = {}
    for k in sorted({f.rsplit(".", 1)[0] for f in z.files}):
        shape = tuple(int(s) for s in z[k + ".shape"])
        a = np.zeros(math.prod(shape))
        a[z[k + ".idx"].astype(np.int64)] = z[k + ".val"]
        W[k] = torch.tensor(a.reshape(shape))
    return W


def written_embed(W, x, side):
    r, c = np.divmod(np.arange(side * side), side)
    return W["emb.row"][r] + W["emb.col"][c] + W["emb.char"][x]


def window(side):
    r, c = np.divmod(np.arange(side * side), side)
    dr, dc = np.meshgrid(np.arange(-2, 3), np.arange(-2, 3), indexing="ij")
    rr, cc = r[:, None] + dr.ravel(), c[:, None] + dc.ravel()
    inside = (rr >= 0) & (rr < side) & (cc >= 0) & (cc < side)
    return torch.tensor(np.where(inside, rr * side + cc, 0)), torch.tensor(inside)


def wstep(W, h, nb, inside):
    """One loop of the written block, float64, attention restricted to the 5x5 window around a cell, where all heads look."""
    Q, K, V = h @ W["L0.Wq"], h @ W["L0.Wk"], h @ W["L0.Wv"]
    Kn, Vn, outs = K[:, nb], V[:, nb], []
    for i in range(NH):
        sl = slice(DK * i, DK * i + DK)
        s = torch.einsum("bnd,bnjd->bnj", Q[..., sl], Kn[..., sl]) / math.sqrt(DK)
        outs.append(torch.einsum("bnj,bnjd->bnd", s.masked_fill(~inside, -math.inf).softmax(-1), Vn[..., sl]))
    h = h + torch.cat(outs, -1) @ W["L0.Wo"]
    return h + torch.relu(h @ W["L0.W1"] + W["L0.b1"]) @ W["L0.W2"] + W["L0.b2"]


def wrun(W, x, side, keep=False):
    """x: (B, N) ids. Runs until the state is a fixed point (or 2N loops). Returns final h, T (loops that changed
    something, per batch: max), trajectory (list of (B,N,35) float64 states) if keep."""
    nb, inside = window(side)
    h = written_embed(W, x, side)
    traj, T = [h], 0
    for _ in range(2 * side * side):
        h2 = wstep(W, h, nb, inside)
        if torch.equal(h2, h):
            break
        h, T = h2, T + 1
        if keep:
            traj.append(h)
    return h, T, traj


def written_answer(W, h):
    return (h @ W["out.W"] + W["out.b"]).argmax(-1)


def aux_table(W, side):
    """For each head and cell: the cell the written network attends to (its scores use positions only)."""
    h = written_embed(W, np.zeros(side * side, dtype=np.int64), side)[None]
    Q, K = h @ W["L0.Wq"], h @ W["L0.Wk"]
    return torch.stack([(Q[0, :, DK * i:DK * i + DK] @ K[0, :, DK * i:DK * i + DK].T).argmax(-1) for i in range(NH)])


class Net(nn.Module):
    def __init__(s, out_init=0.1):
        super().__init__()
        g = lambda *sh, std: nn.Parameter(torch.randn(*sh) * std)
        z = lambda n: nn.Parameter(torch.zeros(n))
        s.er, s.ec, s.eh = g(NPOS, D, std=1.0), g(NPOS, D, std=1.0), g(5, D, std=1.0)
        s.wq, s.wk, s.wv = (g(D, 32, std=D ** -.5) for _ in range(3))
        s.wo = g(32, D, std=out_init * 32 ** -.5)
        s.w1, s.b1, s.w2, s.b2 = g(D, DFF, std=D ** -.5), z(DFF), g(DFF, D, std=out_init * DFF ** -.5), z(D)
        s.wout, s.bout = g(D, 5, std=D ** -.5), z(5)
        s.register_buffer("sc", torch.ones(D))  # kept so that the weight files load; always 1
        s.register_buffer("lgrid", torch.zeros(D))  # kept so that the weight files load; not used

    def embed(s, x, side):
        r, c = np.divmod(np.arange(side * side), side)
        return s.er[r] + s.ec[c] + s.eh[x]

    def readout(s, h):
        return h @ s.wout + s.bout

    def block(s, h, scores=False):
        B, N, _ = h.shape
        q, k, v = ((h @ w).view(B, N, NH, DK).transpose(1, 2) for w in (s.wq, s.wk, s.wv))
        sc = None
        if scores or h.dtype != torch.float32:
            sc = q @ k.transpose(-1, -2) / math.sqrt(DK)
            o = sc.softmax(-1) @ v
        else:
            o = F.scaled_dot_product_attention(q, k, v)
        h = h + o.transpose(1, 2).reshape(B, N, NH * DK) @ s.wo
        h = h + torch.relu(h @ s.w1 + s.b1) @ s.w2 + s.b2
        return (h, sc) if scores else h

    def step(s, h):  # one loop
        return s.block(h / s.sc) * s.sc

    def step_scores(s, h):
        o, sc = s.block(h / s.sc, True)
        return o * s.sc, sc

    @staticmethod
    def from_written(W):
        n = Net().double()
        with torch.no_grad():
            n.er.copy_(W["emb.row"]); n.ec.copy_(W["emb.col"]); n.eh.copy_(W["emb.char"])
            n.wq.copy_(W["L0.Wq"]); n.wk.copy_(W["L0.Wk"]); n.wv.copy_(W["L0.Wv"]); n.wo.copy_(W["L0.Wo"])
            n.w1.copy_(W["L0.W1"]); n.b1.copy_(W["L0.b1"]); n.w2.copy_(W["L0.W2"]); n.b2.copy_(W["L0.b2"])
            n.wout.copy_(W["out.W"]); n.bout.copy_(W["out.b"])
        return n


def maze_check(q, out, n):
    """q, out: grids as n*n characters. (valid: the 'o' cells plus S and G form one simple S -> G path over open cells;
    shortest; equal to the shortest path that is smallest in move order D < L < R < U, the dataset's tie-break)."""
    nb = lambda p: [(p[0] + a, p[1] + b) for a, b in ((1, 0), (0, -1), (0, 1), (-1, 0))]          # D, L, R, U
    s, g = (divmod(q.index(ch), n) for ch in "SG")
    dist, queue = {g: 0}, [g]                                        # BFS from G
    for p in queue:
        for x in nb(p):
            if 0 <= min(x) and max(x) < n and q[x[0] * n + x[1]] != "#" and x not in dist:
                dist[x] = dist[p] + 1
                queue.append(x)
    best, p = list(q), s                                            # from S, always the first neighbour one step closer
    while s in dist and p != g:
        p = next(x for x in nb(p) if dist.get(x) == dist[p] - 1)
        best[p[0] * n + p[1]] = "o" if p != g else "G"
    marked = {divmod(i, n) for i, ch in enumerate(out) if ch in "oSG"}
    valid = len(out) == len(q) and all(x == y or (x, y) == (" ", "o") for x, y in zip(q, out)) and all(
        sum(x in marked for x in nb(p)) == (1 if p in (s, g) else 2) for p in marked)
    seen, queue = {s}, [s]
    for p in queue:
        for x in nb(p):
            if x in marked and x not in seen:
                seen.add(x)
                queue.append(x)
    valid = valid and seen == marked
    return valid, valid and len(marked) - 1 == dist.get(s), "".join(best) == out
