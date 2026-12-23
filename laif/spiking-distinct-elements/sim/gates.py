"""The network of Theorem 1, gate by gate, for small sizes: every neuron is a threshold gate with one sign, one round per edge.
After every cycle all memory bits are compared with the registers of distinct.py, and at the end of every presentation the output."""
import math, random, sys, time
import numpy as np, scipy.sparse as sp
from distinct import Net, enc, level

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

def output(G, C0, a, r, kap, Lam):
    """digits of round(2^a * floor(2^kap r (-ln(1 - y/r))) / 2^kap) for y = C0 < r/2: table, two shifts, rounding"""
    half = (r + 1) // 2; const = [int(2 ** kap * r * -math.log(1 - y / r)) for y in range(half)]; w = max(c.bit_length() for c in const)
    num = [(x, 2 ** i) for i, x in enumerate(C0)]; anum = [(x, 2 ** i) for i, x in enumerate(a)]; minus = lambda l: [(x, -v) for x, v in l]
    eq = lambda l, y: G.AND([G.gate(l, y), G.gate(minus(l), -y)])
    ys = [eq(num, y) for y in range(half)]; digit = [G.OR([ys[y] for y in range(half) if const[y] >> i & 1]) for i in range(w)]
    al = [eq(anum, t) for t in range(Lam + 1)]; lo = [G.OR([al[t] for t in range(Lam + 1) if t % w == s]) for s in range(w)]
    hi = [G.OR([al[t] for t in range(Lam + 1) if t // w == q]) for q in range(Lam // w + 1)]
    one = [G.OR([G.AND([digit[i], lo[s]]) for i in range(w) for s in range(w) if i + s == p] or [G.gate([], 1)]) for p in range(2 * w)]
    two = [G.OR([G.AND([one[p - w * q], hi[q]]) for q in range(len(hi)) if 0 <= p - w * q < 2 * w] or [G.gate([], 1)]) for p in range(w + Lam + 1)]
    I = two[kap:]; return [G.XOR(b, G.AND([two[kap - 1]] + I[:i])) for i, b in enumerate(I)], const

def build(r, g, Lam, kap, cell, lev):
    G = Gates(); n = len(cell); B = r // g; L, U = 7 * g, 6 * g; bits = lambda m: max(1, m.bit_length()); X = [G.gate([], 1) for _ in range(n)]
    A, Bp = [G.gate([], 1) for _ in range(2)]; wA, wB, w3, c = [G.gate([], 1) for _ in range(4)]          # wired to the clock at the end
    def read(cond): i = G.latch(); G.inp[i] += [(c, 1), (w3, -4)] + [(X[k], 1) for k in range(n) if cond(k)]; return i
    blk = [read(lambda k: cell[k] // g == b) for b in range(B)]; pos = [read(lambda k: cell[k] % g >> i & 1) for i in range(bits(g - 1))]
    lam = [read(lambda k: lev[k] >> i & 1) for i in range(bits(Lam))]; there = read(lambda k: True)
    mem = [[G.latch() for _ in range(L)] for _ in range(B)]; tag = [G.latch() for _ in range(B)]; ptr = [G.latch() for _ in range(B)]
    a = [G.latch() for _ in range(bits(Lam + 1))]; C = [[G.latch() for _ in range(bits(r))] for _ in range(U + 1)]
    line = [G.OR([G.AND([A, blk[b]]), G.AND([Bp, ptr[b]])]) for b in range(B)]
    s = [G.OR([G.AND([line[b], mem[b][q]]) for b in range(B)]) for q in range(L)]
    stale = G.XOR(G.OR([G.AND([line[b], tag[b]]) for b in range(B)]), a[0])
    zeros = [[G.gate([(x, -1) for x in s[:q]], k - q) for k in range(g + 1)] for q in range(L)]             # at least k zeros before position q
    one = [[G.AND([s[q], zeros[q][k]], [zeros[q][k + 1]]) for q in range(L)] for k in range(g)]
    V = [[G.gate([(x, 1) for x in one[k]], u) for u in range(1, U + 2)] for k in range(g)]                 # value of cell k is >= u
    V1 = [[G.OR([G.AND([V[k][u]], [stale]), G.AND([V[k][u + 1], stale])]) for u in range(U)] for k in range(g)]
    W = [G.gate([(x, 2 ** i) for i, x in enumerate(lam)] + [(x, -2 ** i) for i, x in enumerate(a)], u - 1) for u in range(1, U + 1)]
    at = [G.AND([A, there] + [p for i, p in enumerate(pos) if k >> i & 1], [p for i, p in enumerate(pos) if not k >> i & 1]) for k in range(g)]
    V2 = [[G.OR([V1[k][u], G.AND([at[k], W[u]])]) for u in range(U)] for k in range(g)]
    end = [[G.gate([(x, 1) for j in range(k + 1) for x in V2[j]], q - k) for q in range(L + 1)] for k in range(g)]   # zero number k is at q or later
    new = [G.AND([end[g - 1][q + 1]], [G.AND([end[k][q]], [end[k][q + 1]]) for k in range(g)]) for q in range(L)]
    for b in range(B):
        for w in (wA, wB):
            for q in range(L): G.write(mem[b][q], [w, line[b]], new[q])
            G.write(tag[b], [w, line[b]], a[0])
        G.inp[ptr[(b + 1) % B]].append((G.AND([w3, ptr[b]]), 4)); G.inp[ptr[b]].append((G.AND([w3, ptr[b]]), -2))
    for u in range(U):
        inc = G.OR([G.AND([at[k], V2[k][u]], [V1[k][u]]) for k in range(g)])
        for i, x in enumerate(C[u]): G.write(x, [wA], G.XOR(x, G.AND([inc] + C[u][:i])))
    big = G.gate([(x, 2 * 2 ** i) for i, x in enumerate(C[0])], r); never = G.gate([], 1)
    for u in range(U + 1):
        for i, x in enumerate(C[u]): G.write(x, [w3, big], C[u + 1][i] if u < U else never)
    for i, x in enumerate(a): G.write(x, [w3, big], G.XOR(x, G.AND(a[:i]) if i else big))
    out, const = output(G, C[0], a, r, kap, Lam)
    d = 24; tA, tB, t3 = d, 2 * d, 2 * d + 6; P0 = t3 + 5; ring = [G.gate([], 1) for _ in range(P0)]; D = 24
    for i in range(P0): G.inp[ring[i]].append((ring[i - 1], 1))
    def at_times(neuron, times): G.inp[neuron] += [(ring[t - 1], 1) for t in times]
    G.inp[c].append((ring[P0 - 1], 1)); at_times(wA, [tA]); at_times(wB, [tB]); at_times(w3, [t3]); at_times(A, range(1, tA + 1)); at_times(Bp, range(tA + 3, tB + 1))
    return G, dict(X=X, mem=mem, tag=tag, ptr=ptr, a=a, C=C, out=out, c=c, first=ring[0]), const, P0, D

def run(r, g, Lam, items, kap=6):
    n = 2 ** Lam; cell = [random.randrange(r) for _ in range(n)]; lev = [level(Lam) for _ in range(n)]
    G, R, const, P0, D = build(r, g, Lam, kap, cell, lev); P = 2 * P0 + D; M, thr, neg = G.matrix(); net = Net(r, g); x = np.zeros(len(thr), dtype=np.int64)
    for i in (R['first'], R['c'], R['ptr'][0]): x[i] = 1; x[neg.get(i, i)] = 1
    val = lambda l: sum(int(x[i]) << k for k, i in enumerate(l)); L = 7 * g; pool = random.sample(range(n), min(n, random.choice((4, 16, 64)))); checks = shown = late = 0; changed = -P0 - D
    for t in range(items * P):
        if t % P == 0: it = random.choice(pool) if random.random() < .9 else None                             # sometimes no item
        x[R['X']] = 0
        if it is not None: x[R['X'][it]] = 1
        if t % P0 == 0:
            assert x[R['c']] == 1
            for b in range(r // g): assert ''.join(str(x[i]) for i in R['mem'][b]) == net.mem[b][0].ljust(L, '0') and x[R['tag'][b]] == net.mem[b][1], (t, b)
            assert val(R['a']) == net.a and [val(c) for c in R['C']] == net.C and [int(x[i]) for i in R['ptr']] == [int(b == net.ptr) for b in range(r // g)], t
            old = net.a, net.C[0]; net.cycle(None if it is None else (cell[it], lev[it])); checks += 1
            if (net.a, net.C[0]) != old: changed = t; double = 2 * net.C[0] >= r or t >= P0 and prev == it   # a base that has to grow twice in a row
            prev = it
        if t % P == P - 1:
            if t - changed < P0 + D: assert double; late += 1           # excluded for large r by Lemma 2 (i)
            else: assert val(R['out']) == (const[net.C[0]] * 2 ** net.a + 2 ** (kap - 1)) >> kap, t; shown += 1
        x = (M @ x >= thr).astype(np.int64)
    return len(thr) - n, checks, net.a, shown, late

if __name__ == '__main__':
    random.seed(int(sys.argv[1])); stop = time.time() + float(sys.argv[2])
    for r, kap in ((8, 6), (16, 4)):                                 # the output part alone, for bases up to 40
        G = Gates(); C0 = [G.latch() for _ in range(5)]; a = [G.latch() for _ in range(6)]; out, const = output(G, C0, a, r, kap, 40); M, thr, neg = G.matrix()
        for y in range(r // 2):
            for t in range(41):
                x = np.zeros(len(thr), dtype=np.int64)
                for i, b in [(C0[i], y >> i & 1) for i in range(5)] + [(a[i], t >> i & 1) for i in range(6)]: x[i] = b; x[neg.get(i, i)] = b
                for _ in range(20): x = (M @ x >= thr).astype(np.int64)
                assert sum(int(x[i]) << k for k, i in enumerate(out)) == (const[y] * 2 ** t + 2 ** (kap - 1)) >> kap, (r, y, t)
    print('output part: all values of C_0 and all bases up to 40 right')
    total = {}
    while time.time() < stop:
        r, g = random.choice(((4, 2), (8, 4), (12, 4))); N, checks, a, shown, late = run(r, g, 6, 60); q = total.setdefault((r, g), [0, 0, 0, N, 0, 0]); q[4] += shown; q[5] += late; q[0] += 1; q[1] += checks; q[2] = max(q[2], a)
    for (r, g), q in sorted(total.items()): print('r = %d, g = %d: %d streams, %d cycles, largest base %d, %d neurons; all registers right, %d outputs right, %d not compared' % (r, g, *q))
