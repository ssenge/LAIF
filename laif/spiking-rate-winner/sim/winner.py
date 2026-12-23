"""Winner-take-all for firing rates, gate by gate: threshold gates with non-negative bias, one sign for the outgoing weights of each neuron, all
neurons off in round 0. Input i fires with probability r_i in every round. The network is compared with the algorithm on the same spikes."""
import math, random, sys, time
import numpy as np

class Net:
    def __init__(self, n): self.n = n; self.inp = [[] for _ in range(n)]; self.thr = [1] * n
    def gate(self, inputs, thr): assert thr >= 1; self.inp.append(list(inputs)); self.thr.append(thr); return len(self.thr) - 1
    def AND(self, yes, no=()): return self.gate([(x, 1) for x in yes] + [(x, -1) for x in no], len(yes))
    def latch(self): i = self.gate([], 2); self.inp[i].append((i, 2)); return i
    def finish(self, outputs):
        signs = {}
        for l in self.inp:
            for x, w in l: signs.setdefault(x, set()).add(w > 0)
        assert all(signs.get(x, {True}) == {True} for x in list(range(self.n)) + outputs)
        both = sorted(x for x, s in signs.items() if len(s) == 2); N = len(self.thr); neg = {x: N + k for k, x in enumerate(both)}
        src = self.inp + [self.inp[x] for x in both]; self.t = np.array(self.thr + [self.thr[x] for x in both]); self.M = np.zeros((len(src),) * 2, dtype=np.int64)
        for i, l in enumerate(src):
            for x, w in l: self.M[i, neg[x] if w < 0 and x in neg else x] += w
        self.size = N + len(both) - self.n - len(outputs)

def build(A, nu, mu, K):
    """A blocks of 2^nu inputs, windows of 2^(mu + k) samples in stage k = 0..K"""
    G = Net(A << nu); n = G.n; on = G.gate([(i, 1) for i in range(n)], 1); G.inp[on].append((on, 1)); on2 = G.gate([(on, 1)], 1)
    ring = [G.gate([], 1) for _ in range(12)]
    for i in range(12): G.inp[ring[i]].append((ring[i - 1], 1))
    G.inp[ring[0]].append((G.AND([on], [on2]), 1)); done = G.latch(); S = G.AND([ring[0]], [done]); c = G.AND([ring[7]], [done])
    P, T, st = [[G.latch() for _ in range(m)] for m in (nu, mu + K, K)]; F = [G.latch() for _ in range(A)]; y = []
    for i in range(n):                                               # reads input i when it is its turn, and stays on if it has won
        p = i % 2 ** nu; y.append(G.gate([(i, 1), (S, 1), (F[i >> nu], 2)] + [(b, 2 if p >> q & 1 else -2) for q, b in enumerate(P)], 2 + 2 * bin(p).count('1')))
    cnt = [[G.latch() for _ in range(mu + 1)] for _ in range(A)]; flag = []
    for a in range(A):
        full = G.gate([(b, 2 ** q) for q, b in enumerate(cnt[a])], 3 * 2 ** (mu - 2)); flag.append(full); hit = G.gate([(y[(a << nu) + p], 1) for p in range(2 ** nu)], 1)
        inc = G.AND([hit, ring[3]], [full])                          # counts up to three quarters of 2^mu
        for q, b in enumerate(cnt[a]): up(G, b, [inc], cnt[a][:q])
    some = G.gate([(f, 1) for f in flag], 1); last = G.gate([(b, 1) for b in T] + [(s, -1) for s in st] + [(on, 1)], mu + 1); wrap = G.gate([(b, 1) for b in P] + [(on, 1)], nu + 1)
    win = G.AND([c, last, some]); nxt = G.AND([c, last], [some]); go = G.AND([c], [last]); G.inp[done].append((win, 2))
    for a in range(A): G.inp[F[a]].append((G.AND([win, G.AND([flag[a]], flag[:a])]), 2))
    for a in range(A):
        for b in cnt[a]: G.inp[b].append((nxt, -2))
    for q, b in enumerate(T): up(G, b, [go], T[:q]); G.inp[b].append((nxt, -2))
    for q, b in enumerate(P): up(G, b, [nxt], P[:q])
    for q, b in enumerate(st): G.inp[b].append((G.AND([nxt, wrap] + ([st[q - 1]] if q else [])), 2))
    G.finish(y); return G, y, S

def up(G, b, pulse, low):                                            # one digit of "add 1"
    G.inp[b] += [(G.AND(pulse + low, [b]), 2), (G.AND(pulse + low + [b]), -2)]

def build_fair(nu):
    """in every slot a random input is read; the first one that fires at its turn has won"""
    n = 2 ** nu; G = Net(n); on = G.gate([(i, 1) for i in range(n)], 1); G.inp[on].append((on, 1)); on2 = G.gate([(on, 1)], 1); ring = [G.gate([], 1) for _ in range(9)]
    for i in range(9): G.inp[ring[i]].append((ring[i - 1], 1))
    G.inp[ring[3]].append((G.AND([on], [on2]), 1)); done = G.latch(); S = G.AND([ring[8]], [done]); c = G.AND([ring[3]], [done]); P = [G.latch() for _ in range(nu)]; coins = [G.gate([], 1) for _ in P]
    for b, z in zip(P, coins): z = G.gate([(z, 1)], 1); G.inp[b] += [(G.AND([c, z]), 4), (G.AND([c], [z]), -2)]
    y = [G.gate([(i, 1), (S, 1), (done, 2)] + [(b, 2 if i >> q & 1 else -2) for q, b in enumerate(P)], 2 + 2 * bin(i).count('1')) for i in range(n)]
    G.inp[done].append((G.gate([(o, 1) for o in y], 1), 2)); G.finish(y); return G, y, coins

class Algorithm:
    def __init__(self, A, nu, mu, K): self.A, self.nu, self.mu, self.K = A, nu, mu, K; self.p = self.k = self.t = 0; self.c = [0] * A; self.won = None
    def sample(self, fired):
        h = 3 * 2 ** (self.mu - 2)
        for a in range(self.A): self.c[a] = min(h, self.c[a] + fired[(a << self.nu) + self.p])
        self.t += 1
        if self.t < 2 ** (self.mu + self.k): return
        good = [a for a in range(self.A) if self.c[a] == h]; self.t = 0
        if good: self.won = (good[0] << self.nu) + self.p; return
        self.c = [0] * self.A; self.p += 1
        if self.p == 2 ** self.nu: self.p = 0; self.k = min(self.K, self.k + 1)

def rates(n, low): r = 2.0 ** -random.uniform(0, low); return [r if i == 0 else r * random.choice((.24, .2, random.random() * .25)) for i in random.sample(range(n), n)]

if __name__ == '__main__':
    random.seed(int(sys.argv[1])); np.random.seed(int(sys.argv[1])); total = float(sys.argv[2]); cases = ((1, 3, 3, 3), (2, 2, 3, 3), (8, 0, 3, 3), (1, 5, 4, 2), (4, 3, 4, 2), (32, 0, 4, 2))
    for A, nu, mu, K in cases:
        G, y, S = build(A, nu, mu, K); n = G.n; stop = time.time() + total / 2 / len(cases); runs = rounds = 0
        while time.time() < stop:
            r = np.array(rates(n, K - 1)); x = np.zeros(len(G.t), dtype=np.int64); alg = Algorithm(A, nu, mu, K); t = after = 0
            while after < 60:
                x[:n] = np.random.random(n) < r
                if x[S] and alg.won is None: alg.sample([int(v) for v in x[:n]])
                x = (G.M @ x >= G.t).astype(np.int64); t += 1
                if alg.won is not None:
                    after += 1
                    if after > 20: assert [i for i in range(n) if x[y[i]]] == [alg.won], (A, nu, t)
            runs += 1; rounds += t
        print('A = %d, n = %d: %d auxiliary neurons; %d runs, same winner as the algorithm in all, %d rounds on average' % (A, n, G.size, runs, rounds / runs))
    G, y, coins = build_fair(3); r = np.array([.8, .4, .2, .2, .1, .1, .1, .1]); wins = np.zeros(8, dtype=int); stop = time.time() + total / 4
    while time.time() < stop:
        x = np.zeros(len(G.t), dtype=np.int64); seen = 0
        while seen < 30:
            x[:8] = np.random.random(8) < r; x[coins] = np.random.randint(0, 2, 3); x = (G.M @ x >= G.t).astype(np.int64); on = np.nonzero(x[y])[0]
            if seen or len(on): seen += 1
            if seen == 10: first = on
            if seen >= 10: assert len(on) == 1 and on[0] == first[0]
        wins[on[0]] += 1
    e = wins.sum() * r / r.sum(); print('proportional choice, n = 8: %d auxiliary neurons; %d runs, chi-square %.1f with 7 degrees of freedom' % (G.size, wins.sum(), ((wins - e) ** 2 / e).sum()))
    stop = time.time() + total / 4; runs = bad = 0
    while time.time() < stop:                                        # the algorithm alone, windows with binomial counts
        n = 256; mu = 8; r = np.array(rates(n, 6)); k = 0; won = None
        while won is None:
            good = np.nonzero(np.random.binomial(2 ** (mu + k), r) >= 3 * 2 ** (mu - 2))[0]; won = good[0] if len(good) else None; k += 1
        runs += 1; bad += r[won] <= r.max() / 4
    print('algorithm, n = 256, windows of 256 * 2^k: %d runs, %d winners below a quarter of the highest rate' % (runs, bad))
