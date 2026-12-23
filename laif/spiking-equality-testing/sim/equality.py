"""Exact equality test, gate by gate: threshold gates with non-negative bias, one sign for the outgoing weights of each neuron, all neurons off in round 0."""
import itertools, math, random, sys, time
import numpy as np

class Net:
    def __init__(self, n): self.n = 2 * n; self.inp = [[] for _ in range(2 * n)]; self.thr = [1] * (2 * n); self.coins = []
    def gate(self, inputs, thr): assert thr >= 1; self.inp.append(list(inputs)); self.thr.append(thr); return len(self.thr) - 1
    def coin(self): self.coins.append(self.gate([], 1)); return self.coins[-1]
    def finish(self):                                                # neurons with weights of both signs get a second copy
        signs = {}
        for l in self.inp:
            for x, w in l: signs.setdefault(x, set()).add(w > 0)
        assert all(signs.get(x, {True}) == {True} for x in range(self.n)) and all(signs[x] == {True} for x in self.coins)
        both = sorted(x for x, s in signs.items() if len(s) == 2); N = len(self.thr); neg = {x: N + k for k, x in enumerate(both)}
        src = [self.inp[i] for i in range(N)] + [self.inp[x] for x in both]; self.t = np.array([self.thr[i] for i in range(N)] + [self.thr[x] for x in both], dtype=object)
        self.M = np.zeros((N + len(both),) * 2, dtype=object)
        for i, l in enumerate(src):
            for x, w in l: self.M[i, neg[x] if w < 0 and x in neg else x] += w
        self.t = self.t.astype(np.int64); self.M = self.M.astype(np.int64); self.size = N + len(both) - self.n - 1     # without inputs and output

def build(n, R, bits, rand):
    """R[j][i]: weight of input i in function j; bits: S_j(X) < 2^bits. rand: random function in every cycle, else one after the other"""
    G = Net(n); M = len(R); Q = 2 ** bits; on = G.gate([(x, 1) for x in range(2 * n)], 1); on2 = G.gate([(on, 1)], 1); start = G.gate([(on, 1), (on2, -1)], 1)
    tau = [G.gate([], 1) for _ in range(4 * bits + 5)]               # ring: four rounds for each digit, five to change the function
    for i in range(1, len(tau)): G.inp[tau[i]].append((tau[i - 1], 1))
    G.inp[tau[0]].append((tau[-1], 1)); end = tau[4 * bits]
    if rand:
        mu = int(math.log2(M)); assert 2 ** mu == M; y = [G.gate([], 2) for _ in range(mu)]; load = G.gate([(start, 1), (tau[4 * bits + 1], 1)], 1); G.inp[tau[4 * bits + 2]].append((start, 1))
        for b in y: G.inp[b] += [(b, 2), (end, -2), (G.gate([(G.coin(), 1), (load, 1)], 2), 2)]
        sel = [G.gate([(on, 1)] + [(b, 1 if j >> q & 1 else -1) for q, b in enumerate(y)], 1 + bin(j).count('1')) for j in range(M)]
    else:
        G.inp[tau[0]].append((start, 1)); sel = [G.gate([], 2) for _ in range(M)]; G.inp[sel[0]].append((start, 2))
        for j, s in enumerate(sel): a = G.gate([(end, 1), (s, 1)], 2); G.inp[s] += [(s, 2), (a, -2)]; G.inp[sel[(j + 1) % M]].append((a, 2 if M > 1 else 4))
    r = [G.gate([], 2) for _ in range(bits)]; c = []
    for part in (0, 1):
        comp = [G.gate([(sel[j], Q)] + [(part * n + i, R[j][i]) for i in range(n) if R[j][i]] + [(r[q], -2 ** q) for q in range(bits)] + [(tau[4 * (bits - 1 - q)], -2 ** q) for q in range(bits)], Q) for j in range(M)]
        c.append(G.gate([(x, 1) for x in comp], 1))
    for q in range(bits): look = tau[4 * (bits - 1 - q) + 2]; G.inp[r[q]] += [(r[q], 2), (end, -4), (G.gate([(look, 1), (c[0], 1)], 2), 2)]
    see = G.gate([(tau[4 * d + 1], 1) for d in range(bits)], 1); z = G.gate([], 1); G.inp[z].append((z, 1))
    for p in (0, 1): G.inp[z].append((G.gate([(see, 1), (c[p], 1), (c[1 - p], -1)], 2), 1))
    G.finish(); return G, z, len(tau)

def run(G, z, X, rounds):
    x = np.zeros(len(G.t), dtype=np.int64); x[:G.n] = X
    for t in range(rounds):
        x = (G.M @ x >= G.t).astype(np.int64); x[:G.n] = X
        for c in G.coins: x[c] = random.getrandbits(1)
    return int(x[z])

def pairs(n):
    X = [random.getrandbits(1) for _ in range(n)]; k = random.random()
    if k < .1: X = [0] * n
    Y = list(X)
    if random.random() < .6:
        for i in random.sample(range(n), random.choice((1, 1, 2, n // 2))): Y[i] ^= 1
    return X, Y

if __name__ == '__main__':
    random.seed(int(sys.argv[1])); T = float(sys.argv[2])
    G, z, P = build(4, [[1, 2, 0, 0], [0, 0, 1, 2]], 2, False)       # all pairs for n = 4
    assert all(run(G, z, X, 2 * P + 6) == (X[:4] != X[4:]) for X in itertools.product((0, 1), repeat=8)); print('n = 4: all 256 pairs right, %d auxiliary neurons' % G.size)
    for n, b in ((36, 6), (100, 10), (400, 20)):
        M = -(-n // b); G, z, P = build(n, [[2 ** (i - j * b) if j * b <= i < j * b + b else 0 for i in range(n)] for j in range(M)], b, False); stop = time.time() + T / 6; k = u = 0
        while time.time() < stop: X, Y = pairs(n); assert run(G, z, X + Y, M * P + 6) == (X != Y); k += 1; u += X != Y
        print('n = %d, block length %d: %d pairs (%d different) right, %d auxiliary neurons, %d rounds' % (n, b, k, u, G.size, M * P + 6))
    n, b = 64, 8; M = 128; R = [[random.randrange(2 ** b) for _ in range(n)] for _ in range(M)]; bits = b + 6; G, z, P = build(n, R, bits, True); stop = time.time() + T / 2; k = u = miss = 0
    while time.time() < stop:
        X, Y = pairs(n); out = run(G, z, X + Y, P + 6); assert not (out and X == Y); k += 1; u += X != Y; miss += X != Y and not out
    print('random functions, n = %d, b = %d, M = %d: %d pairs, %d different, %d of them not seen in one cycle; no wrong alarm; %d auxiliary neurons, %d rounds' % (n, b, M, k, u, miss, G.size, P + 6))
