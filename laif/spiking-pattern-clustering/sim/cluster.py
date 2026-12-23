"""Clustering of input patterns with a memory time, gate by gate: threshold gates with non-negative bias, one sign for the outgoing weights of
each neuron, all neurons off in round 0. The conditions of the problem are tested on the outputs. Arguments: seed, seconds."""
import math, random, sys, time
import numpy as np, scipy.sparse as sp

class Net:
    def __init__(self, n): self.n = n; self.inp = [[] for _ in range(n)]; self.thr = [1] * n
    def gate(self, inputs, thr): assert thr >= 1; self.inp.append(list(inputs)); self.thr.append(thr); return len(self.thr) - 1
    def AND(self, yes, no=()): return self.gate([(x, 1) for x in yes] + [(x, -1) for x in no], len(yes))
    def OR(self, xs): return self.gate([(x, 1) for x in xs], 1)
    def latch(self): i = self.gate([], 2); self.inp[i].append((i, 2)); return i
    def finish(self, outputs):
        signs = {}
        for l in self.inp:
            for x, w in l: signs.setdefault(x, set()).add(w > 0)
        assert all(signs.get(x, {True}) == {True} for x in list(range(self.n)) + outputs)
        both = sorted(x for x, s in signs.items() if len(s) == 2); N = len(self.thr); neg = {x: N + k for k, x in enumerate(both)}
        src = self.inp + [self.inp[x] for x in both]; self.t = np.array(self.thr + [self.thr[x] for x in both])
        e = [(i, neg[x] if w < 0 and x in neg else x, w) for i, l in enumerate(src) for x, w in l]; i, j, w = zip(*e)
        self.M = sp.csr_matrix((w, (i, j)), shape=(len(src),) * 2, dtype=np.int64); self.size = N + len(both) - self.n - len(outputs)

def build(n, k, sets, B, W, check=True):
    """k outputs, one subset of the inputs for each sketch bit, B digits for the size of an intersection, epochs of 2^W cycles"""
    G = Net(n); L = len(sets); D = max(4 * B + 6, 16); on = G.OR(range(n)); G.inp[on].append((on, 1)); start = G.AND([on], [G.gate([(on, 1)], 1)])
    ring = [G.gate([], 1) for _ in range(D)]
    for i in range(D): G.inp[ring[i]].append((ring[i - 1], 1))
    G.inp[ring[0]].append((start, 1)); I = [G.latch() for _ in range(2 * L + 2)]; G.inp[I[0]].append((start, 2))
    for i, a in enumerate(I): G.inp[a] += [(G.AND([ring[-1], I[i - 1]]), 2), (G.AND([ring[-1], a]), -2)]
    # one digit after the other of |X and S_l|; only the last digit is kept
    R = [G.latch() for _ in range(B)]; g = [G.gate([(i, 1) for i in S] + [(I[l], len(S) + 1), (I[L + l], len(S) + 1)] + [(r, -2 ** b) for b, r in enumerate(R)], len(S) + 1) for l, S in enumerate(sets)]
    ge = G.OR(g)
    for b, r in enumerate(R): s = 1 + 4 * (B - 1 - b); G.inp[r] += [(ring[0], -2), (ring[s], 2), (G.AND([ring[s + 3]], [ge]), -2)]
    X = [G.latch() for _ in range(L)]; bad = G.latch(); w = ring[4 * B + 2]
    for l, x in enumerate(X): G.inp[x] += [(G.AND([w, I[l], R[0]]), 2), (G.AND([w, I[l]], [R[0]]), -2)]
    old = G.OR([G.AND([I[L + l], x]) for l, x in enumerate(X)]); second = G.OR(I[L:2 * L])
    if check: G.inp[bad] += [(G.AND([w, second, old], [R[0]]), 2), (G.AND([w, second, R[0]], [old]), 2), (G.AND([ring[3], I[0]]), -2)]
    # k stored sketches
    occ, fresh = [[G.latch() for _ in range(k)] for _ in range(2)]; s = [[G.latch() for _ in range(L)] for _ in range(k)]; th = 5 * L // 32
    m = [G.gate([(occ[j], L + 1)] + [(G.AND([x], [s[j][l]]), -1) for l, x in enumerate(X)] + [(G.AND([s[j][l]], [x]), -1) for l, x in enumerate(X)], L + 1 - th) for j in range(k)]
    some = G.OR(m); dec = G.AND([ring[10], I[2 * L]], [bad]); q = []
    for j in range(k):
        ch = G.OR([G.AND([m[j]], m[:j]), G.AND([on] + occ[:j], [occ[j], some])]); take = G.AND([dec, ch]); G.inp[occ[j]].append((take, 2)); G.inp[fresh[j]].append((take, 2))
        for l, x in enumerate(X): G.inp[s[j][l]] += [(G.AND([take, x]), 2), (G.AND([take], [x]), -2)]
        o = G.latch(); G.inp[o] += [(take, 2), (G.AND([dec], [ch]), -2)]; q.append(o)
    c = G.AND([ring[5], I[2 * L + 1]]); T = [G.latch() for _ in range(W)]; tick = G.AND([c] + T)
    for b, t in enumerate(T): G.inp[t] += [(G.AND([c] + T[:b], [t]), 2), (G.AND([c] + T[:b] + [t]), -2)]
    for j in range(k): G.inp[occ[j]].append((G.AND([tick], [fresh[j]]), -2)); G.inp[fresh[j]].append((tick, -2))
    G.finish(q); return G, q, D * (2 * L + 2)

def close(X, d, n):                                                  # changes X in at most d positions, same size
    X = set(X); a = random.sample(sorted(X), d // 2); b = random.sample(sorted(set(range(n)) - X), d // 2); return (X - set(a)) | set(b)

def run(n, p, Delta, k, L, B, W, shows, check=True):
    dp = round(Delta * p); q = min(.5, 1 / (2 * dp)); sets = [[i for i in range(n) if random.random() < q] for _ in range(L)]; G, out, C = build(n, k, sets, B, W, check)
    h = -(-dp // 2); perm = random.sample(range(n), n); base = perm[:p - h]; pool = perm[p - h:]; centres = [set(base) | set(pool[i * h:(i + 1) * h]) for i in range(min(3 * k, len(pool) // h))]
    assert all(len(a ^ b) >= dp for a in centres for b in centres if a is not b) and len(centres) > k
    E = C << W; tp = 2 * C + 20; keep = E - 4 * C; free = 2 * E + 3 * C; x = np.zeros(len(G.t), dtype=np.int64); now = 0; last = {}; name = {}; good = bad = reuse = again = 0; seen = []; slip = False
    for _ in range(shows):
        act = [c for c in last if now - last[c] <= free]; new = [c for c in range(len(centres)) if c not in act]
        c = random.choice(new) if new and len(act) < k and random.random() < .5 else random.choice(act or new); Z = close(centres[c], dp // 16, n); inp = np.zeros(n, dtype=np.int64); inp[list(Z)] = 1
        v = [min(len(Z.intersection(S)), 2 ** B - 1) & 1 for S in sets]; slip |= any((sum(a != b for a, b in zip(u, v)) <= 5 * L // 32) != (d == c) for d, u in seen); seen.append((c, v))
        dur = tp + random.randrange(C); ok = True; first = None
        for t in range(dur + 1):
            x[:n] = inp; y = G.M @ x >= G.t
            if t >= tp:
                f = [j for j, o in enumerate(out) if x[o]]; first = f if first is None else first; ok &= len(f) == 1 and f == first
            x = y.astype(np.int64); now += 1
        known = c in last and now - dur + tp - last[c] <= keep
        if ok and known: ok = name.get(c) == first[0]; again += 1
        if ok: ok = all(name.get(d) != first[0] for d in last if d != c and now - last[d] <= keep)
        reuse += ok and any(name.get(d) == first[0] for d in last if d != c)
        good += ok; bad += not ok
        if first: name[c] = first[0]
        last[c] = now
    return G.size, C, tp, E, good, bad * (not slip), bad * slip, again, reuse

if __name__ == '__main__':
    seed, total = int(sys.argv[1]), float(sys.argv[2]); random.seed(seed); cases = [(700, 128, 1 / 2, 3, 64, 4, 3), (1500, 512, 1 / 8, 4, 64, 5, 3), (300, 16, 1 / 16, 3, 40, 5, 3), (700, 128, 1 / 2, 3, 96, 2, 3)]   # in the last case the cap 2^B - 1 is reached often
    for case in cases:
        stop = time.time() + total / 5; tot = np.zeros(5, dtype=int)
        while time.time() < stop: r = run(*case, 30); tot += r[4:]
        print('n=%d p=%d Delta=%.4f k=%d L=%d B=%d: ' % case[:6] + '%d auxiliary neurons, cycle %d, persistence %d, epoch %d rounds; ' % r[:4] + 'patterns right %d, wrong %d, wrong with an error of the sketches in the run %d, shown again %d, outputs reused %d' % tuple(tot))
    stop = time.time() + total / 5; tot = np.zeros(5, dtype=int)
    while time.time() < stop: tot += run(*cases[0], 30, False)[4:]
    print('control without the second pass: right %d, wrong %d' % tuple(tot[:2]))
