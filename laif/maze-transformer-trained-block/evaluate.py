"""evaluate.py <maze csv> [weights.pt ...]: solve every maze of a file with columns question and answer (900 characters each: '#' wall, ' ' open, S, G;
'o' path cells in the answer), for example test.csv of sapientinc/maze-30x30-hard-1k on Hugging Face. Default: the three files seed11, seed12, seed13.
Embedding and readout are the written ones, the block is the trained one, with softmax attention over all 900 cells in 32 bit. After every loop each
number of the state is rounded to the nearest whole number. A group of 50 mazes stops when a loop changes none of them, at most 1,800 loops.
path: the marked cells are a valid shortest path. exact: all 900 cells equal the given answer. Unfinished mazes count as not solved."""
import sys, csv, os, torch, numpy as np
import maze_net as T
torch.set_num_threads(1); torch.set_grad_enabled(False); dev = torch.device("mps" if torch.backends.mps.is_available() else "cuda" if torch.cuda.is_available() else "cpu")
n, CAP = 30, 1800; rows = list(csv.DictReader(open(sys.argv[1], newline=""))); qs, ans = [r["question"] for r in rows], [r["answer"] for r in rows]
assert qs and all(len(q) == len(a) == n * n for q, a in zip(qs, ans))
W = T.load_written(); h0 = T.written_embed(W, np.array([[T.CH.index(c) for c in q] for q in qs]), n).float(); ow, ob = W["out.W"].float().to(dev), W["out.b"].float().to(dev)
for f in sys.argv[2:] or [os.path.join(T.HERE, "weights", f"seed{s}.pt") for s in (11, 12, 13)]:
    m = T.Net(); m.load_state_dict(torch.load(f, map_location="cpu", weights_only=True)["model"]); m.to(dev); path = exact = unfinished = 0; loops = []
    for i in range(0, len(qs), 50):
        h = h0[i:i + 50].to(dev); last = torch.zeros(len(h), dtype=torch.long)
        for t in range(1, CAP + 1):
            g = m.step(h).round(); ch = (g != h).flatten(1).any(1).cpu(); last[ch] = t; h = g
            if not ch.any(): break
        z = h @ ow + ob; done = ~ch & (torch.isfinite(h).flatten(1).all(1) & torch.isfinite(z).flatten(1).all(1)).cpu(); a = z.argmax(-1).cpu().numpy(); loops += last.tolist()
        for k in range(len(h)):
            s = "".join(T.CH[v] for v in a[k]); d = bool(done[k]); path += d and bool(T.maze_check(qs[i + k], s, n)[1]); exact += d and s == ans[i + k]; unfinished += not d
    print(f"{os.path.basename(f)}: shortest path {path} of {len(qs)}, exact answer {exact}, unfinished {unfinished}, last loop with a change {min(loops)} to {max(loops)}", flush=True)
