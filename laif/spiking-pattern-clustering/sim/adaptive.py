"""Clustering of patterns with different numbers of ones, with one gate for each sketch bit and each block of size classes. Arguments: seed, seconds."""
import math, random, sys, time
import numpy as np
from cluster import Net
from sizes import near, rd

def make(n, e, a1, R, H):
    """a1 classes in a block, R further levels above the class; class t = 0 has the sampling rate 1/2"""
    T = max(n.bit_length() - 1 - e + 2, 2); a = -(-T // a1); top = a1 - 1 + R; M = n + 1; w = []
    for l in range(H):
        lev = [next(i for i in range(200) if random.random() < .5) for _ in range(n)]   # P(level >= j) = 2^-j
        w.append([[M ** min(h - u * a1 - 1, top) if h > u * a1 else 0 for h in lev] for u in range(a)])
    return dict(n=n, e=e, a1=a1, R=R, H=H, a=a, top=top, M=M, w=w, hc=[[random.random() < .5 for _ in range(a)] for _ in range(H)], hf=[[random.random() < .5 for _ in range(a1)] for _ in range(H)])

def sketch(P, X, B):
    t = max(len(X).bit_length() - 1 - P['e'], 0); out = []
    for t in (t, t + 1):
        u, f = divmod(t, P['a1']); par = []
        for l in range(P['H']):
            y = sum(P['w'][l][u][x] for x in X); c = 0
            for pos in range(f + P['R'], f - 1, -1): d = min(y // P['M'] ** pos, 2 ** B - 1); c ^= d & 1; y -= d * P['M'] ** pos
            par.append(c)
        out.append((par, [P['hc'][l][u] for l in range(P['H'])] + [P['hf'][l][f] for l in range(P['H'])]))
    return out

def same(p, q, H):
    diff = lambda a, b: sum(x != y for x, y in zip(a, b))
    return any(diff(p[i][1], q[j][1]) <= H // 4 and diff(p[i][0], q[j][0]) <= H // 10 for i, j in ((0, 0), (0, 1), (1, 0)))

def build(P, k, B, W):
    n, e, a1, R, H, a, top, M = [P[x] for x in ('n', 'e', 'a1', 'R', 'H', 'a', 'top', 'M')]; G = Net(n); L = 2 * H; D = max(5 * B + 9, 20); on = G.OR(range(n)); G.inp[on].append((on, 1))
    start = G.AND([on], [G.gate([(on, 1)], 1)]); ring = [G.gate([], 1) for _ in range(D)]
    for i in range(D): G.inp[ring[i]].append((ring[i - 1], 1))
    G.inp[ring[0]].append((start, 1)); Q = [G.latch() for _ in range(R + 2)]; I = [G.latch() for _ in range(2 * L + 2)]
    for S, pulse in ((Q, [ring[-1]]), (I, [ring[-1], Q[-1]])):       # phases of a slot, slots of a cycle
        G.inp[S[0]].append((start, 2))
        for i, x in enumerate(S): G.inp[x] += [(G.AND(pulse + [S[i - 1]]), 2), (G.AND(pulse + [x]), -2)]
    # class of the pattern: block u and place f, for the class t and for t + 1
    C = [None] + [G.gate([(i, 1) for i in range(n)], 2 ** (e + a1 * u)) for u in range(1, a)]; U0 = [G.AND([C[u] if u else on], C[u + 1:u + 2]) for u in range(a)]
    E = [None] + [G.gate([(i, 1) for i in range(n)] + [(U0[u], 1 - 2 ** (e + a1 * u + f)) for u in range(a)], 1) for f in range(1, a1)]; F0 = [G.AND([E[f] if f else on], E[f + 1:f + 2]) for f in range(a1)]
    p1 = G.OR(I[H:2 * H] + I[L + H:L + 2 * H]); U = [G.OR([G.AND([U0[u]], [p1]), G.AND([U0[u], p1], [F0[-1]])] + ([G.AND([U0[u - 1], p1, F0[-1]])] if u else [])) for u in range(a)]
    F = [G.OR([G.AND([F0[f]], [p1]), G.AND([F0[f - 1], p1])]) for f in range(a1)]
    # digits of the weighted sum, from level f + R down to level f
    pos = [G.latch() for _ in range(top + 1)]; reg = [[G.latch() for _ in range(B)] for _ in pos]; par = G.latch(); big = M ** (top + 1); assert 3 * big < 2 ** 62
    g = [G.gate([(x, w) for x, w in enumerate(P['w'][l][u]) if w] + [(I[l + d], big) for d in (0, H, L, L + H)] + [(U[u], big)] + [(r, -M ** i * 2 ** b) for i, rr in enumerate(reg) for b, r in enumerate(rr)], 2 * big) for l in range(H) for u in range(a)]
    ge = G.OR(g); clear = G.AND([ring[2], Q[0]]); G.inp[par].append((clear, -2))
    for i, rr in enumerate(reg):
        G.inp[pos[i]] += [(clear, -2), (G.AND([ring[-1], pos[i]]), -2)]
        if i >= R: G.inp[pos[i]].append((G.AND([ring[14], Q[0], F[i - R]]), 2))
        for b, r in enumerate(rr): s = 2 + 5 * (B - 1 - b); G.inp[r] += [(clear, -2), (G.AND([ring[s], pos[i]], [Q[0]]), 2), (G.AND([ring[s + 4], pos[i]], [ge, Q[0]]), -2)]
        if i < top: G.inp[pos[i]].append((G.AND([ring[-1], pos[i + 1]], [Q[0]]), 2))
    # position moves down after each digit; the last pulse of the loading phase keeps it
    for i in range(len(pos)): G.inp[pos[i]].append((G.AND([ring[-1], pos[i], Q[0]]), 2))
    low = G.OR([G.AND([p, rr[0]]) for p, rr in zip(pos, reg)]); z = ring[5 * B + 5]; G.inp[par] += [(G.AND([z, low], [par, Q[0]]), 2), (G.AND([z, low, par], [Q[0]]), -2)]
    end = G.AND([ring[5 * B + 7], Q[-1]]); hc, hf = [[G.OR([v[i] for i in range(len(v)) if h[l][i]] or [G.gate([(on, 1)], 2)]) for l in range(H)] for v, h in ((U, P['hc']), (F, P['hf']))]
    X = [G.latch() for _ in range(3 * L)]; bad = G.latch(); G.inp[bad].append((G.AND([ring[3], Q[0], I[0]]), -2))
    for t in range(3):
        for i in range(L):
            x = X[t * L + i]; src = (par, hc[i % H], hf[i % H])[t]; G.inp[x] += [(G.AND([end, I[i], src]), 2), (G.AND([end, I[i]], [src]), -2)]; G.inp[bad] += [(G.AND([end, I[L + i], src], [x]), 2), (G.AND([end, I[L + i], x], [src]), 2)]
    occ, fresh = [[G.latch() for _ in range(k)] for _ in range(2)]; s = [[G.latch() for _ in range(3 * L)] for _ in range(k)]; m = []
    for j in range(k):
        hits = []
        for c, d in ((0, 0), (0, 1), (1, 0)):
            t = []
            for parts, th in (((0,), H // 10), ((1, 2), H // 4)):
                pairs = [(X[(r * 2 + c) * H + l], s[j][(r * 2 + d) * H + l]) for r in parts for l in range(H)]
                t.append(G.gate([(occ[j], len(pairs) + 1)] + [(G.AND([x], [y]), -1) for x, y in pairs] + [(G.AND([y], [x]), -1) for x, y in pairs], len(pairs) + 1 - th))
            hits.append(G.AND(t))
        m.append(G.OR(hits))
    some = G.OR(m); dec = G.AND([ring[14], Q[0], I[2 * L]], [bad]); q = []
    for j in range(k):
        ch = G.OR([G.AND([m[j]], m[:j]), G.AND([on] + occ[:j], [occ[j], some])]); take = G.AND([dec, ch]); G.inp[occ[j]].append((take, 2)); G.inp[fresh[j]].append((take, 2))
        for x, y in zip(X, s[j]): G.inp[y] += [(G.AND([take, x]), 2), (G.AND([take], [x]), -2)]
        o = G.latch(); G.inp[o] += [(take, 2), (G.AND([dec], [ch]), -2)]; q.append(o)
    p = G.AND([ring[5], Q[0], I[2 * L + 1]]); T = [G.latch() for _ in range(W)]; tick = G.AND([p] + T)
    for b, t in enumerate(T): G.inp[t] += [(G.AND([p] + T[:b], [t]), 2), (G.AND([p] + T[:b] + [t]), -2)]
    for j in range(k): G.inp[occ[j]].append((G.AND([tick], [fresh[j]]), -2)); G.inp[fresh[j]].append((tick, -2))
    G.finish(q); return G, q, D * (R + 2) * (2 * L + 2), X

def run(n, Delta, k, H, B, R, a1, W, shows, stop):
    P = make(n, int(math.floor(math.log2(1 / Delta))), a1, R, H); G, out, C, reg = build(P, k, B, W); cen = []
    while len(cen) < 3 * k:
        Y = set(random.sample(range(n), random.choice((1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 32, n - 1)))) if not cen or random.random() < .5 else set(random.choice(cen)); h = math.ceil(Delta * len(Y))
        if random.random() < .5: Y = Y | set(random.sample(sorted(set(range(n)) - Y), min(math.ceil(h / (1 - Delta)), n - len(Y))))
        if Y and all(rd(Y, c) >= Delta for c in cen): cen.append(Y)
    E = C << W; tp = 2 * C + 40; keep = E - 4 * C; free = 2 * E + 3 * C; x = np.zeros(len(G.t), dtype=np.int64); now = 0; last = {}; name = {}; seen = []; slip = False; tot = np.zeros(6, dtype=int)
    for _ in range(shows):
        if time.time() > stop: break
        act = [c for c in last if now - last[c] <= free]; new = [c for c in range(len(cen)) if c not in act]
        c = random.choice(new) if new and len(act) < k and random.random() < .5 else random.choice(act or new); Z = near(cen[c], Delta / 16, n); inp = np.zeros(n, dtype=np.int64); inp[list(Z)] = 1
        v = sketch(P, Z, B); slip |= any(same(v, u, H) != (c == d) for d, u in seen); seen.append((c, v)); want = np.array([b for t in range(2) for b in (v[0][t] + v[1][t] if t == 0 else v[0][1][:H] + v[1][1][:H] + v[0][1][H:] + v[1][1][H:])], dtype=int); ok = True; first = None
        for t in range(tp + random.randrange(C) + 1):
            x[:n] = inp; y = G.M @ x >= G.t
            if t == C + 40 + C: reads = (x[reg] == want).mean()
            if t >= tp: f = [j for j, o in enumerate(out) if x[o]]; first = f if first is None else first; ok &= len(f) == 1 and f == first
            x = y.astype(np.int64); now += 1
        known = c in last and now - (t - tp) - last[c] <= keep
        if ok and known: ok = name.get(c) == first[0]
        if ok: ok = all(name.get(d) != first[0] for d in last if d != c and now - last[d] <= keep)
        tot += [ok, not ok and not slip, not ok and slip, known, bool(ok and any(name.get(d) == first[0] for d in last if d != c)), reads == 1]
        if first: name[c] = first[0]
        last[c] = now
    return G.size, C, P['a'], tot

if __name__ == '__main__':
    seed, total = int(sys.argv[1]), float(sys.argv[2]); random.seed(seed)
    for n, Delta, k, H, B, R, a1, W in ((60, 1 / 2, 2, 30, 3, 5, 3, 3), (100, 1 / 2, 2, 30, 3, 5, 2, 3)):
        stop = time.time() + total / 2; tot = np.zeros(6, dtype=int)
        while time.time() < stop: g, C, a, t = run(n, Delta, k, H, B, R, a1, W, 20, stop); tot += t
        print('n=%d Delta=%.2f k=%d H=%d, %d blocks of %d classes: %d auxiliary neurons, cycle %d; right %d, wrong %d, wrong with an error of the sketches in the run %d, shown again %d, outputs reused %d, register equal to the sketch %d' % (n, Delta, k, H, a, a1, g, C, *tot))
