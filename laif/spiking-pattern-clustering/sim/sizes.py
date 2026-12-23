"""Clustering of patterns with different numbers of ones: the network of cluster.py with sketches for two sizes. Arguments: seed, seconds."""
import math, random, sys, time
import numpy as np
from cluster import Net

def build(n, k, sets, B, W):
    """sets[i][l]: subset for size class i and sketch bit l; a pattern of class s uses the classes s and s + 1"""
    G = Net(n); K = len(sets) - 1; H = len(sets[0]); L = 2 * H; D = max(4 * B + 6, 18); on = G.OR(range(n)); G.inp[on].append((on, 1)); start = G.AND([on], [G.gate([(on, 1)], 1)])
    ring = [G.gate([], 1) for _ in range(D)]
    for i in range(D): G.inp[ring[i]].append((ring[i - 1], 1))
    G.inp[ring[0]].append((start, 1)); I = [G.latch() for _ in range(2 * L + 2)]; G.inp[I[0]].append((start, 2))
    for i, a in enumerate(I): G.inp[a] += [(G.AND([ring[-1], I[i - 1]]), 2), (G.AND([ring[-1], a]), -2)]
    big = [G.gate([(i, 1) for i in range(n)], 2 ** i) for i in range(K)]; z = [G.AND([big[i]], big[i + 1:i + 2]) for i in range(K)]; mod = [G.OR(z[r::3]) if z[r::3] else None for r in range(3)]
    R = [G.latch() for _ in range(B)]; g = []; M = n + 1              # slot l < H: class s; slot H + l: class s + 1
    for i in range(K + 1):
        for l, S in enumerate(sets[i]):
            for part in (0, 1):
                if 0 <= i - part < K: a = l + part * H; g.append(G.gate([(x, 1) for x in S] + [(I[a], M), (I[L + a], M), (z[i - part], M)] + [(r, -2 ** b) for b, r in enumerate(R)], 2 * M))
    ge = G.OR(g)
    for b, r in enumerate(R): s = 1 + 4 * (B - 1 - b); G.inp[r] += [(ring[0], -2), (ring[s], 2), (G.AND([ring[s + 3]], [ge]), -2)]
    X = [G.latch() for _ in range(L)]; bad = G.latch(); w = ring[4 * B + 2]
    for l, x in enumerate(X): G.inp[x] += [(G.AND([w, I[l], R[0]]), 2), (G.AND([w, I[l]], [R[0]]), -2)]
    old = G.OR([G.AND([I[L + l], x]) for l, x in enumerate(X)]); second = G.OR(I[L:2 * L])
    c = [G.latch() for _ in range(3)]                                # the class modulo 3, also read twice
    for r in range(3):
        yes = [mod[r]] if mod[r] is not None else [G.gate([(on, 1)], 2)]
        G.inp[c[r]] += [(G.AND([w, I[0]] + yes), 2), (G.AND([w, I[0]], yes), -2)]; G.inp[bad] += [(G.AND([w, I[L]] + yes, [c[r]]), 2), (G.AND([w, I[L], c[r]], yes), 2)]
    G.inp[bad] += [(G.AND([w, second, old], [R[0]]), 2), (G.AND([w, second, R[0]], [old]), 2), (G.AND([ring[3], I[0]]), -2)]
    occ, fresh = [[G.latch() for _ in range(k)] for _ in range(2)]; s = [[G.latch() for _ in range(L)] for _ in range(k)]; cs = [[G.latch() for _ in range(3)] for _ in range(k)]; th = 5 * H // 32; m = []
    for j in range(k):
        rel = [G.OR([G.AND([occ[j], c[(r + d) % 3], cs[j][r]]) for r in range(3)]) for d in range(3)]; hits = []   # class here minus stored class, modulo 3
        for d, a, b in ((0, 0, 0), (1, 0, H), (2, H, 0)):
            hits.append(G.gate([(rel[d], H + 1)] + [(G.AND([X[a + l]], [s[j][b + l]]), -1) for l in range(H)] + [(G.AND([s[j][b + l]], [X[a + l]]), -1) for l in range(H)], H + 1 - th))
        m.append(G.OR(hits))
    some = G.OR(m); dec = G.AND([ring[12], I[2 * L]], [bad]); q = []
    for j in range(k):
        ch = G.OR([G.AND([m[j]], m[:j]), G.AND([on] + occ[:j], [occ[j], some])]); take = G.AND([dec, ch]); G.inp[occ[j]].append((take, 2)); G.inp[fresh[j]].append((take, 2))
        for x, y in zip(X + c, s[j] + cs[j]): G.inp[y] += [(G.AND([take, x]), 2), (G.AND([take], [x]), -2)]
        o = G.latch(); G.inp[o] += [(take, 2), (G.AND([dec], [ch]), -2)]; q.append(o)
    p = G.AND([ring[5], I[2 * L + 1]]); T = [G.latch() for _ in range(W)]; tick = G.AND([p] + T)
    for b, t in enumerate(T): G.inp[t] += [(G.AND([p] + T[:b], [t]), 2), (G.AND([p] + T[:b] + [t]), -2)]
    for j in range(k): G.inp[occ[j]].append((G.AND([tick], [fresh[j]]), -2)); G.inp[fresh[j]].append((tick, -2))
    G.finish(q); return G, q, D * (2 * L + 2)

def rd(a, b): return len(a ^ b) / max(len(a), len(b))
def near(X, r, n):                                                   # flips positions, relative distance at most r
    while True:
        d = random.randint(0, int(r * len(X))); Y = X ^ set(random.sample(sorted(X), min(d, len(X))) if random.random() < .5 else random.sample(range(n), d))
        if Y and rd(X, Y) <= r: return Y

def run(n, Delta, k, H, B, W, shows, alpha=40):
    K = n.bit_length(); sets = [[[x for x in range(n) if random.random() < min(.5, 1 / (2 * Delta * 2 ** i))] for _ in range(H)] for i in range(K + 1)]; G, out, C = build(n, k, sets, B, W); cen = []
    base = set(random.sample(range(n), random.choice((120, 128, 136, 250, 256))))
    while len(cen) < 3 * k:                                          # nested and shifted centres of many sizes, many of them at the critical distance
        m = random.random(); Y = set(random.choice(cen)) if cen and m < .7 else set(random.sample(range(n), 2 ** random.randint(3, K - 2) + random.randint(-2, 2))) if m < .9 else set(base)
        if m < .7: h = math.ceil(Delta * len(Y) / (1 - Delta) + 1) if m < .35 else math.ceil(Delta * len(Y)); Y = Y | set(random.sample(sorted(set(range(n)) - Y), min(h, n - len(Y)))) if m < .35 else Y - set(random.sample(sorted(Y), min(h, len(Y) - 1)))
        if Y and all(rd(Y, c) >= Delta for c in cen): cen.append(Y)
    E = C << W; tp = 2 * C + 20; keep = E - 4 * C; free = 2 * E + 3 * C; x = np.zeros(len(G.t), dtype=np.int64); now = 0; last = {}; name = {}; seen = []; slip = False; tot = np.zeros(5, dtype=int)
    def sketch(Z): s = len(Z).bit_length() - 1; return s, [[min(len(Z.intersection(S)), 2 ** B - 1) & 1 for S in sets[i]] for i in (s, s + 1)]
    def same(a, b):
        d = (a[0] - b[0]) % 3; u, v = (a[1][0], b[1][0]) if d == 0 else (a[1][0], b[1][1]) if d == 1 else (a[1][1], b[1][0]); return sum(p != q for p, q in zip(u, v)) <= 5 * H // 32
    for _ in range(shows):
        act = [c for c in last if now - last[c] <= free]; new = [c for c in range(len(cen)) if c not in act]
        c = random.choice(new) if new and len(act) < k and random.random() < .5 else random.choice(act or new); Z = near(cen[c], Delta / alpha, n); inp = np.zeros(n, dtype=np.int64); inp[list(Z)] = 1
        v = sketch(Z); slip |= any(same(v, u) != (c == d) for d, u in seen); seen.append((c, v)); dur = tp + random.randrange(C); ok = True; first = None
        for t in range(dur + 1):
            x[:n] = inp; y = G.M @ x >= G.t
            if t >= tp: f = [j for j, o in enumerate(out) if x[o]]; first = f if first is None else first; ok &= len(f) == 1 and f == first
            x = y.astype(np.int64); now += 1
        known = c in last and now - dur + tp - last[c] <= keep
        if ok and known: ok = name.get(c) == first[0]
        if ok: ok = all(name.get(d) != first[0] for d in last if d != c and now - last[d] <= keep)
        tot += [ok, not ok and not slip, not ok and slip, known, bool(ok and any(name.get(d) == first[0] for d in last if d != c))]
        if first: name[c] = first[0]
        last[c] = now
    return G.size, C, sorted(len(c) for c in cen), tot

if __name__ == '__main__':
    seed, total = int(sys.argv[1]), float(sys.argv[2]); random.seed(seed)
    for n, Delta, k, H, B, W, alpha in ((400, 1 / 2, 3, 48, 4, 3, 40), (600, 1 / 8, 3, 48, 6, 3, 40), (400, 1 / 2, 3, 64, 4, 3, 16)):   # the last one is harder than Theorem 5
        stop = time.time() + total / 3; tot = np.zeros(5, dtype=int); sizes = set()
        while time.time() < stop: g, C, sz, t = run(n, Delta, k, H, B, W, 20, alpha); tot += t; sizes |= set(sz)
        print('n=%d Delta=%.3f k=%d H=%d alpha=%d: %d auxiliary neurons, cycle %d, centres with %d to %d ones; right %d, wrong %d, wrong with an error of the sketches in the run %d, shown again %d, outputs reused %d' % (n, Delta, k, H, alpha, g, C, min(sizes), max(sizes), *tot))
