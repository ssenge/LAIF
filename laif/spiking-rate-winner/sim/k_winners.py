"""k winners for firing rates, gate by gate, with O(log n) auxiliary neurons: the outputs keep their own state by self-loops.
The network is compared with the algorithm on the same spikes. Arguments: seed, seconds."""
import random, sys, time
import numpy as np
from winner import Net, up

def build(nu, mu, K, k):
    n = 2 ** nu; G = Net(n); on = G.gate([(i, 1) for i in range(n)], 1); G.inp[on].append((on, 1)); start = G.AND([on], [G.gate([(on, 1)], 1)]); ring = [G.gate([], 1) for _ in range(13)]
    for i in range(13): G.inp[ring[i]].append((ring[i - 1], 1))
    G.inp[ring[0]].append((start, 1)); P, T, st, cnt, c = [[G.latch() for _ in range(m)] for m in (nu, mu + K, K, mu, k.bit_length())]
    done = G.gate([(b, 2 ** q) for q, b in enumerate(c)], k); S = [(G.AND([ring[0], b], [done]), G.AND([ring[0]], [b, done])) for b in P]
    y = [G.gate([], 2 * nu + 1) for _ in range(n)]; hit = G.gate([(o, 1) for o in y] + [(b, -2 ** q) for q, b in enumerate(c)], 1)
    full = G.gate([(b, 2 ** q) for q, b in enumerate(cnt)], 3 * 2 ** (mu - 2) - 1); inc = G.AND([hit, ring[4]], [full]); acc = G.AND([hit, ring[4], full])
    kill = [(G.AND([inc, b]), G.AND([inc], [b])) for b in P]; rest = G.gate([(inc, 1)], 1)
    for i, o in enumerate(y): G.inp[o] += [(i, 1), (o, 2 * nu + 1)] + ([(rest, 2 * nu - 2)] if nu > 1 else []) + [(s[1 - (i >> q & 1)], 2) for q, s in enumerate(S)] + [(s[1 - (i >> q & 1)], -2) for q, s in enumerate(kill)]
    for q, b in enumerate(cnt): up(G, b, [inc], cnt[:q])
    for q, b in enumerate(c): up(G, b, [acc], c[:q])
    e = G.AND([ring[9]], [done]); last = G.gate([(b, 1) for b in T] + [(s, -1) for s in st] + [(on, 1)], mu + 1); nxt = G.AND([e, last]); go = G.AND([e], [last]); wrap = G.gate([(b, 1) for b in P] + [(on, 1)], nu + 1)
    for b in cnt: G.inp[b].append((nxt, -2))
    for q, b in enumerate(T): up(G, b, [go], T[:q]); G.inp[b].append((nxt, -2))
    for q, b in enumerate(P): up(G, b, [nxt], P[:q])
    for q, b in enumerate(st): G.inp[b].append((G.AND([nxt, wrap] + ([st[q - 1]] if q else [])), 2))
    G.finish(y); return G, y, S[0]

def run(nu, mu, K, k, r):
    n = 2 ** nu; G, y, S = build(nu, mu, K, k); x = np.zeros(len(G.t), dtype=np.int64); h = 3 * 2 ** (mu - 2); won = set(); p = s = t = z = 0; rounds = after = 0
    while after < 40:
        x[:n] = np.random.random(n) < r; read = x[S[0]] or x[S[1]]
        if read:                                                     # the algorithm sees the same spikes
            assert len(won) < k
            if x[p] and p not in won: z += 1; won |= {p} if z == h else set()
            t += 1
            if t == 2 ** (mu + s) and len(won) < k: t = z = 0; p = (p + 1) % n; s = min(s + (p == 0), K)
        x = (G.M @ x >= G.t).astype(np.int64); rounds += 1
        if len(won) == k:
            after += 1
            if after > 8: assert {i for i, o in enumerate(y) if x[o]} == won, (won, [i for i, o in enumerate(y) if x[o]])
    return G.size, rounds, won

if __name__ == '__main__':
    seed, total = int(sys.argv[1]), float(sys.argv[2]); random.seed(seed); np.random.seed(seed); cases = [(3, 3, 3, 2), (3, 3, 3, 5), (4, 3, 4, 3), (5, 4, 3, 4)]
    for nu, mu, K, k in cases:
        stop = time.time() + total / 4; runs = tot = low = 0
        while time.time() < stop: r = np.random.permutation(np.r_[np.random.uniform(2. ** -K, 1, k), np.random.uniform(0, 1, 2 ** nu - k) ** 3]); g, t, w = run(nu, mu, K, k, r); runs += 1; tot += t; low += min(r[list(w)]) <= np.sort(r)[-k] / 4
        print('n = %d, k = %d: %d auxiliary neurons; %d runs, same %d winners as the algorithm in all, %d rounds on average; runs with a winner of at most a quarter of the k-th rate (windows of %d * 2^s): %d' % (2 ** nu, k, g, runs, k, tot // runs, 2 ** mu, low))
    n, k, mu, K = 256, 10, 9, 5; bad = runs = 0; stop = time.time() + 5   # the algorithm alone, windows as in the lemma, critical rates
    while time.time() < stop:
        top = 2. ** -np.random.uniform(0, 4); r = np.random.permutation(np.r_[np.full(k, top), np.full(n - k, top / 4)]); won = set()
        for s in range(K + 1):
            for p in range(n):
                if len(won) < k and p not in won and np.random.binomial(2 ** (mu + s), r[p]) >= 3 * 2 ** (mu - 2): won.add(p)
        runs += 1; bad += len(won) < k or min(r[list(won)]) < top
    print('algorithm, n = 256, k = 10, windows of 512 * 2^s: %d runs, %d wrong' % (runs, bad))
