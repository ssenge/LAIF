"""Approximate median of a stream with O(1/eps) stored items: register-level run of the network.
Epoch 0 stores k items. Epoch j >= 1 has k 2^(j-1) items and ends with k items of weight 2^(j-1), which are merged with the past."""
import random, sys, time

def caps(a): return [2 ** (a - (a - h) // 2) for h in range(a + 1)]                 # k = 2^a, levels 0..H with H = a

def stone(x):
    """bitonic sort of 2^a items: a phases of a steps, every step a perfect shuffle and then the comparators (2i, 2i+1)"""
    N = len(x); a = N.bit_length() - 1
    for p in range(1, a + 1):
        for s in range(1, a + 1):
            x = [x[i // 2 + (i % 2) * N // 2] for i in range(N)]; u = p + s - a       # active if u >= 1
            for i in range(N // 2):
                down = p < a and u >= 1 and i >> (u - 1) & 1
                if u >= 1 and (x[2 * i] > x[2 * i + 1]) != bool(down) and x[2 * i] != x[2 * i + 1]: x[2 * i], x[2 * i + 1] = x[2 * i + 1], x[2 * i]
    return x

class Sketch:
    def __init__(self, a, coin=lambda key: random.getrandbits(1)):
        self.a, self.k, self.cap, self.coin = a, 2 ** a, caps(a), coin
        self.lev = [[] for _ in self.cap]; self.past = []; self.j = self.c = self.U = 0; self.hold = None
    def entry(self): return max(0, self.a - max(0, self.j - 1))
    def group(self): return max(0, self.j - 1 - self.a)                             # log2 of the group size of the sampler
    def item(self, v):
        s = self.group()
        if self.c == 0: self.U = sum(self.coin(('U', q)) << q for q in range(s))
        if self.c == self.U: self.hold = v
        self.c += 1
        if self.c < 2 ** s: return
        self.c = 0; self.lev[self.entry()].insert(0, self.hold)
        for h in range(self.a):
            assert len(self.lev[h]) <= self.cap[h]
            if len(self.lev[h]) == self.cap[h]: self.lev[h + 1] = stone(self.lev[h])[self.coin(h)::2] + self.lev[h + 1]; self.lev[h] = []
        if len(self.lev[-1]) == self.k:
            assert not any(self.lev[:-1])
            self.past = stone(self.past + self.lev[-1])[self.coin(self.a)::2] if self.past else self.lev[-1]; self.lev[-1] = []; self.j += 1
    def stored(self): return [(v, 2 ** h) for h, l in enumerate(self.lev) for v in l] + [(v, 2 ** self.a) for v in self.past]
    def query(self, bits):
        S = self.stored(); y = 0
        for i in reversed(range(bits)):
            mid = y + 2 ** i - 1
            if 2 * sum(w for v, w in S if v <= mid) < sum(w for v, w in S): y += 2 ** i
        return y

if __name__ == '__main__':
    random.seed(int(sys.argv[1])); stop = time.time() + float(sys.argv[2])
    for a in range(1, 7):
        for _ in range(200): x = [random.randrange(random.choice((3, 1000))) for _ in range(2 ** a)]; assert stone(x) == sorted(x)
    stat = {}
    while time.time() < stop:
        a = random.choice((3, 4, 5, 6)); k = 2 ** a; bits = random.choice((4, 12)); N = int(k * 2 ** random.uniform(0, min(2 * a + 1, 17 - a))); S = Sketch(a)
        f = random.choice((lambda t: random.randrange(2 ** bits), lambda t: t * 2 ** bits // N, lambda t: (t * 2 ** bits // N if t % 2 else 2 ** bits - 1 - t * 2 ** bits // N), lambda t: int(2 ** (bits * random.random())) - 1))
        xs = [f(t) for t in range(N)]
        for v in xs: S.item(v)
        y = S.query(bits); assert y in set(xs)
        done = N - S.c; W = sum(w for _, w in S.stored()); assert W * 2.0 ** (max(0, S.j - 1) - a) == done
        lo, hi = sum(v < y for v in xs), sum(v <= y for v in xs); e = max(0, lo - N / 2, N / 2 - hi) / N; q = stat.setdefault(k, []); q.append((e * k, S.group()))
    for k, q in sorted(stat.items()):
        e = sorted(x for x, _ in q); print('k = %d: %d streams, %d with a sampler; rank error * k / N: root mean square %.2f, two thirds below %.2f, largest %.2f' % (k, len(q), sum(g > 0 for _, g in q), (sum(x * x for x in e) / len(e)) ** .5, e[len(e) * 2 // 3], e[-1]))
