"""The network of Theorem 1, gate by gate, for small sizes: every neuron is a threshold gate with one sign, one round per edge, and the coins are
neurons that fire with probability 1/2 in every round. At the end of every slot all stored bits and the output are compared with median.py."""
import random, sys, time
import numpy as np, scipy.sparse as sp
from median import Sketch, caps

class Gates:
    def __init__(self): self.inp, self.thr, self.name = [], [], {}
    def gate(self, inputs, thr):                                     # inputs: list of (neuron, weight); fires if the sum is >= thr
        self.inp.append(list(inputs)); self.thr.append(thr); return len(self.thr) - 1
    def AND(self, yes, no=()): return self.gate([(x, 1) for x in yes] + [(x, -1) for x in no], len(yes))
    def OR(self, xs): return self.gate([(x, 1) for x in xs], 1)
    def XOR(self, x, y): return self.OR([self.AND([x], [y]), self.AND([y], [x])])
    def latch(self): i = self.gate([], 2); self.inp[i].append((i, 2)); return i
    def write(self, bit, pulse, new):                                # pulse: list of neurons that are all on in the round of writing
        self.inp[bit] += [(self.AND(pulse + [new]), 4), (self.AND(pulse, [new]), -2)]
    def matrix(self):                                                # a neuron with weights of both signs is split into two copies
        signs = {}
        for l in self.inp:
            for x, w in l: signs.setdefault(x, set()).add(w > 0)
        N = len(self.thr); neg = {x: N + k for k, x in enumerate(sorted(x for x, s in signs.items() if len(s) == 2))}
        rows, cols, vals = [], [], []
        for i, l in enumerate(self.inp):
            for t in [i] + ([neg[i]] if i in neg else []):
                for x, w in l: rows.append(t); cols.append(neg[x] if w < 0 and x in neg else x); vals.append(w)
        M = sp.csr_matrix((vals, (rows, cols)), shape=(N + len(neg),) * 2, dtype=np.int64); C = M.tocsc()
        assert all(len({v > 0 for v in C.data[C.indptr[j]:C.indptr[j + 1]] if v}) <= 1 for j in range(N + len(neg)))
        return M, np.array(self.thr + [self.thr[x] for x in neg]), neg

def build(a, ell, mbits):
    G = Gates(); k = 2 ** a; cap = caps(a); n = 2 ** ell; clocks = []; now = [2]
    def clk(times): i = G.gate([], 1); clocks.append((i, list(times))); return i
    def tick(d): now[0] += d; return clk([now[0]])
    coins = {}
    def coin(key, before=0): coins[key] = G.gate([], 1), now[0] - before - 1; return G.OR([coins[key][0]])   # only the relay may be split into copies
    X = [G.gate([], 1) for _ in range(n)]; first = clk([0]); last = clk([]); x = []
    for i in range(ell + 1):                                         # the item in binary and one neuron for "an item is there"
        l = G.latch(); G.inp[l] += [(first, 1), (last, -4)] + [(X[v], 1) for v in range(n) if i == ell or v >> i & 1]; x.append(l)
    there = x.pop(); c, U, s = [[G.latch() for _ in range(mbits)] for _ in range(3)]; hold = [G.latch() for _ in range(ell)]; ge = G.latch(); old = G.latch(); e = [G.latch() for _ in cap]
    slot = lambda: [G.latch() for _ in range(ell + 1)]               # value bits and the valid bit
    past = [slot() for _ in range(k)]; lev = [[slot() for _ in range(m)] for m in cap]; never = G.gate([], 1); one = G.gate([], 0)
    t = tick(2); zero = G.gate([(b, -1) for b in c], 0)
    for q in range(mbits): G.write(U[q], [t, zero, there], G.AND([coin(('U', q), 1), s[q]]))
    t = tick(5); same = G.AND([G.gate([(b, z * 2 ** q) for q in range(mbits) for b, z in ((c[q], y), (U[q], -y))], 0) for y in (1, -1)] + [there])
    for q in range(ell): G.write(hold[q], [t, same], x[q])
    G.write(ge, [t], G.AND([there, G.gate([(b, 1) for b in c] + [(b, -1) for b in s], 0)]))
    t = tick(5)
    for q in range(mbits): G.write(c[q], [t, there], G.AND([G.XOR(c[q], G.AND(c[:q]) if q else one)], [ge]))
    def shift(h, pulse, new):
        A = lev[h]
        for i in range(len(A)):
            for q in range(ell + 1): G.write(A[i][q], pulse, new[i][q] if i < len(new) else A[i - len(new)][q])
    for h in range(a + 1): shift(h, [t, ge, e[h]], [hold + [one]])
    def sort(A, on):
        N = len(A); b = N.bit_length() - 1; act = clk([]); D = [clk([]) for _ in range(b)]; go = clk([]); times = dict(clocks); half = N // 2
        for p in range(1, b + 1):
            for r in range(1, b + 1):
                u = p + r - b; span = range(now[0] + 3, now[0] + 11); now[0] += 10; times[go].append(now[0])
                if u >= 1: times[act].extend(span)
                if u >= 1 and p < b: times[D[u - 1]].extend(span)
        for i in range(half):
            P, Q = A[i], A[i + half]; diff = [(y, z * 2 ** q) for q in range(ell) for y, z in ((P[q], 1), (Q[q], -1))]; down = G.OR([D[u] for u in range(b) if i >> u & 1] or [never])
            swap = G.OR([G.AND([act, G.gate(diff, 1)], [down]), G.AND([act, down, G.gate([(y, -z) for y, z in diff], 1)])])
            for q in range(ell + 1):
                G.write(A[2 * i][q], [go, on], G.OR([G.AND([swap, Q[q]]), G.AND([P[q]], [swap])])); G.write(A[2 * i + 1][q], [go, on], G.OR([G.AND([swap, P[q]]), G.AND([Q[q]], [swap])]))
    def half(A, b): return [[G.OR([G.AND([A[2 * i + 1][q], b]), G.AND([A[2 * i][q]], [b])]) for q in range(ell + 1)] for i in range(len(A) // 2)]
    draws = {}
    for h in range(a):
        now[0] += 4; full = G.OR([lev[h][-1][ell]]); sort(lev[h], full); b = G.latch(); t = tick(4); G.write(b, [t], coin(h)); t = tick(7); shift(h + 1, [t, full], half(lev[h], b))
        for S in lev[h]:
            for y in S: G.write(y, [t, full], never)
    now[0] += 4; full = G.OR([lev[a][-1][ell]]); sort(past + lev[a], G.AND([full, old])); b = G.latch(); t = tick(4); G.write(b, [t], coin(a)); t = tick(7); H = half(past + lev[a], b); young = G.gate([(old, -1)], 0)
    for i in range(k):
        for q in range(ell + 1): G.write(past[i][q], [t, full, old], H[i][q]); G.write(past[i][q], [t, full, young], lev[a][i][q]); G.write(lev[a][i][q], [t, full], never)
    G.write(old, [t, full], one)                                     # the next epoch
    for h in range(a + 1): G.write(e[h], [t, full, old], e[h + 1] if 0 < h < a else G.OR([e[0], e[1]]) if h == 0 else never)
    for q in range(mbits): G.write(s[q], [t, full, old, e[0]], s[q - 1] if q else one)
    Y = [G.latch() for _ in range(ell)]; O = [G.latch() for _ in range(ell)]; t = tick(4)
    for y in Y: G.write(y, [t], never)
    M = [G.OR([Y[q], clk([])]) for q in range(ell)]; low = [l for l, _ in clocks[-ell:]]; times = dict(clocks)
    stored = [(S, 2 ** h) for h in range(a + 1) for S in lev[h]] + [(S, k) for S in past]
    le = [(G.gate([(S[ell], n)] + [z for q in range(ell) for z in ((M[q], 2 ** q), (S[q], -2 ** q))], n), w) for S, w in stored]
    less = G.gate([(y, -2 * w) for y, w in le] + [(S[ell], w) for S, w in stored], 1)
    for i in reversed(range(ell)):
        for q in range(i): times[low[q]].extend(range(now[0] + 3, now[0] + 11))
        t = tick(10); G.write(Y[i], [t], less)
    t = tick(4)
    for q in range(ell): G.write(O[q], [t], Y[q])
    times[last].append(now[0] + 1); P = now[0] + 6; ring = [G.gate([], 1) for _ in range(P)]
    for i in range(P): G.inp[ring[i]].append((ring[i - 1], 1))
    for i, ts in clocks: G.inp[i] += [(ring[t - 1], 1) for t in ts]
    return G, dict(X=X, past=past, lev=lev, c=c, s=s, e=e, O=O, first=first, ring=ring[0], old=old), coins, P

def run(a, ell, N):
    G, R, coins, P = build(a, ell, 8); M, thr, neg = G.matrix(); x = np.zeros(len(thr), dtype=np.int64); keys = list(coins); seen = {}
    idx = [coins[key][0] for key in keys]; assert not any(i in neg for i in idx)
    for i in (R['first'], R['ring'], R['e'][a]): x[i] = 1; x[neg.get(i, i)] = 1
    val = lambda l: sum(int(x[i]) << q for q, i in enumerate(l)); S = Sketch(a, lambda key: seen[key]); done = 0
    while done < N:
        it = random.randrange(2 ** ell) if random.random() < .9 else None; done += it is not None
        for t in range(P):
            x[R['X']] = 0
            if it is not None: x[R['X'][it]] = 1
            flips = [random.getrandbits(1) for _ in keys]; x[idx] = flips
            for m, key in enumerate(keys):
                if t == coins[key][1]: seen[key] = flips[m]          # the round in which the network reads this coin
            x = (M @ x >= thr).astype(np.int64)
        if it is not None: S.item(it)
        full = lambda l, m: [(v, 1) for v in l] + [(0, 0)] * (m - len(l)); got = lambda A: [(val(z[:ell]), int(x[z[ell]])) for z in A]
        assert got(R['past']) == full(S.past, S.k), done
        for h in range(a + 1): assert got(R['lev'][h]) == full(S.lev[h], S.cap[h]), (done, h)
        assert val(R['c']) == S.c and val(R['s']) == 2 ** S.group() - 1 and [int(x[i]) for i in R['e']] == [int(h == S.entry()) for h in range(a + 1)] and int(x[R['old']]) == (S.j > 0), done
        assert val(R['O']) == S.query(ell), done
    return len(thr) - 2 ** ell, P, S.j, S.group()

if __name__ == '__main__':
    random.seed(int(sys.argv[1])); stop = time.time() + float(sys.argv[2]); total = {}
    while time.time() < stop:
        a, ell, N = random.choice(((1, 4, 40), (2, 4, 90), (3, 5, 100))); size, P, j, s = run(a, ell, N); q = total.setdefault((a, ell, N), [0, size, P, 0, 0]); q[0] += 1; q[3] = max(q[3], j); q[4] = max(q[4], 2 ** s)
    for (a, ell, N), q in sorted(total.items()): print('k = %d, n = %d: %d streams of %d items, %d neurons, slots of %d rounds, last epoch %d, sampler groups up to %d: all bits and outputs right' % (2 ** a, 2 ** ell, q[0], N, *q[1:]))
