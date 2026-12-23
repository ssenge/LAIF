"""A winner from every initial state, gate by gate: the network repeats the algorithm for ever and replaces its winner only if the winner's own
count is too small. All neurons start in random states. As soon as the ring is in order, the registers are compared with the algorithm in every
slot, and the outputs in every round. Arguments: seed, seconds."""
import random, sys, time
import numpy as np
from winner import Net, up

def build(nu, mu, K, D=12, readers=False):
    """D rounds for a slot; readers: n more auxiliary neurons read the inputs in place of the outputs"""
    n = 2 ** nu; G = Net(n); on = G.gate([(i, 1) for i in range(n)], 1); G.inp[on].append((on, 1)); ring = [G.gate([], 1) for _ in range(D)]
    G.inp[ring[0]] += [(on, 1)] + [(r, -1) for r in ring[:-1]]        # a new spike only if no other one is on its way
    for i in range(1, D): G.inp[ring[i]].append((ring[i - 1], 1))
    P, T, st, cnt, H, old = [[G.latch() for _ in range(m)] for m in (nu, mu + K, K, mu, nu, mu - 3)]
    if readers: read = [[G.gate([(G.AND([ring[0]] + [P[q]] * b, [P[q]] * (1 - b)), 1), (G.AND([ring[1]] + [H[q]] * b, [H[q]] * (1 - b)), 1)], 1) for b in (0, 1)] for q in range(nu)]
    line = [[G.gate([(G.AND([on] + [H[q]] * b, [H[q]] * (1 - b) + ([] if readers else [ring[0]])), 1)] + ([] if readers else [(G.AND([ring[0]] + [P[q]] * b, [P[q]] * (1 - b)), 1)]), 1) for b in (0, 1)] for q in range(nu)]
    if readers:
        y = [G.gate([(line[q][i >> q & 1], 1) for q in range(nu)], nu) for i in range(n)]; z = [G.gate([(i, 1)] + [(read[q][i >> q & 1], 2) for q in range(nu)], 2 * nu + 1) for i in range(n)]
    else: e = G.AND([on], [ring[1], ring[2]]); z = y = [G.gate([(i, 1), (e, 1)] + [(line[q][i >> q & 1], 2) for q in range(nu)], 2 * nu + 1) for i in range(n)]
    hit = G.gate([(o, 1) for o in z], 1); val = lambda l: [(b, 2 ** q) for q, b in enumerate(l)]; full = G.gate(val(cnt), 3 * 2 ** (mu - 2)); keep = G.gate(val(old), 2 ** (mu - 4))
    inc, inc2 = G.AND([hit, ring[4]], [full]), G.AND([hit, ring[5]], [keep])
    for q, b in enumerate(cnt): up(G, b, [inc], cnt[:q])
    for q, b in enumerate(old): up(G, b, [inc2], old[:q])
    last = G.gate([(b, 1) for b in T] + [(s, -1) for s in st] + [(on, 1)], mu + 1); wrap = G.gate([(b, 1) for b in P] + [(on, 1)], nu + 1); w = ring[-3]
    go, nxt, win = G.AND([w], [last]), G.AND([w, last], [full]), G.AND([w, last, full])
    for q, b in enumerate(T): up(G, b, [go], T[:q])
    for q, b in enumerate(P): up(G, b, [nxt], P[:q])
    for q, b in enumerate(st): G.inp[b].append((G.AND([nxt, wrap] + ([st[q - 1]] if q else [])), 2))
    for b in T + cnt + old: G.inp[b] += [(nxt, -2), (win, -2)]
    for b in P + st: G.inp[b].append((win, -2))
    for p, h in zip(P, H): G.inp[h] += [(G.AND([w, last, full, p], [keep]), 2), (G.AND([w, last, full], [keep, p]), -2)]
    G.finish(y); return G, y, ring, (P, T, st, cnt, H, old)

class Algorithm:
    def __init__(self, nu, mu, K, regs): self.nu, self.mu, self.K = nu, mu, K; self.p, self.t, self.st, self.c, self.h, self.o = regs; self.epochs = self.changes = 0
    def slot(self, a, b):                                            # a: spike of the input at the position, b: spike of the winner
        if self.c < 3 * 2 ** (self.mu - 2): self.c += a
        if self.o < 2 ** (self.mu - 4): self.o += b
        if bin(self.t).count('1') < self.mu + bin(self.st).count('1'): self.t += 1; return
        if self.c >= 3 * 2 ** (self.mu - 2):
            self.epochs += 1
            if self.o < 2 ** (self.mu - 4): self.changes += self.h != self.p; self.h = self.p
            self.p = self.st = 0
        else:
            self.p += 1
            if self.p == 2 ** self.nu: self.p = 0; self.st = (self.st | self.st << 1 | 1) % 2 ** self.K
        self.t = self.c = self.o = 0
    def regs(self): return [self.p, self.t, self.st, self.c, self.h, self.o]

def run(net, nu, mu, K, D, readers, r, rounds):
    G, y, ring, R = net; n = 2 ** nu; x = (np.random.random(len(G.t)) < random.choice((0, .1, .5, .9))).astype(np.int64); val = lambda: [int(sum(int(x[b]) << q for q, b in enumerate(l))) for l in R]; alg = None; good = 0
    ready = None
    for t in range(rounds):
        x[:n] = np.random.random(n) < r
        if x[ring[0]] and ready is None and t > 2 * D: assert sum(x[ring]) == 1; ready = t; alg = Algorithm(nu, mu, K, val())
        if ready is not None:
            j = (t - ready) % D; assert x[ring[j]] == 1 and sum(x[ring]) == 1
            if j == 0 and t > ready: alg.slot(a, b); assert val() == alg.regs(), (t, val(), alg.regs())
            if j == 2: a = int(x[alg.p])
            if j == 3: b = int(x[alg.h])
            out = [i for i in range(n) if x[y[i]]]
            if t > ready + 3: shown = alg.h if j > 1 else old        # a new winner is shown from round 2 of a slot on
            if t > ready + D:
                if readers or j not in (3, 4): assert out == [shown], (t, j, out, shown)
                else: assert len(out) <= 1
            if j == 2: old = alg.h
        x = (G.M @ x >= G.t).astype(np.int64)
    return alg

if __name__ == '__main__':
    seed, total = int(sys.argv[1]), float(sys.argv[2]); random.seed(seed); np.random.seed(seed); cases = [(2, 5, 2, 12, False), (3, 5, 2, 12, False), (3, 5, 2, 12, True), (4, 5, 1, 20, False)]
    for nu, mu, K, D, readers in cases:
        net = build(nu, mu, K, D, readers); stop = time.time() + total / 5; runs = ep = ch = 0; n = 2 ** nu
        while time.time() < stop:
            top = 2. ** -random.uniform(0, K); r = np.array([top if i == 0 else top * random.choice((0, .02, .1, .24, .6, 1)) for i in random.sample(range(n), n)]); a = run(net, nu, mu, K, D, readers, r, 40000); runs += 1; ep += a.epochs; ch += a.changes
        print('n = %d, slots of %d rounds, %s: %d auxiliary neurons; %d random initial states, all registers and outputs as in the algorithm; %d repetitions, %d changes of the winner' % (n, D, 'n readers' if readers else 'outputs read', net[0].size, runs, ep, ch), flush=True)
    n, K, mu = 256, 6, 11; m = 2 ** mu; stop = time.time() + total / 5; runs = bad = more = rep = 0      # the algorithm alone, whole windows at once
    while time.time() < stop:
        top = 2. ** -random.uniform(0, K); r = top * np.random.choice((0, 1 / 64, 1 / 32, 1 / 16, 1 / 8, .24, .5, 1), n); r[random.randrange(n)] = top; h = random.randrange(n); ch = 0; runs += 1
        for e in range(30):
            k = 0
            while True:
                c = np.random.binomial(m << k, r); ok = np.nonzero(c >= 3 * m // 4)[0]
                if len(ok): break
                k = min(k + 1, K)
            if np.random.binomial(m << k, r[h]) < m // 16: ch += h != ok[0]; h = ok[0]
            bad += r[h] <= top / 64; rep += 1; ch = 0 if e == 0 else ch
        more += ch > 1
    print('algorithm alone, n = 256, m = 2048: %d initial winners, %d repetitions, %d times a winner of rate at most r*/64, %d runs with more than one change after the first repetition' % (runs, rep, bad, more))
