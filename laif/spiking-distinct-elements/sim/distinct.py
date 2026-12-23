"""Distinct elements with r cells in O(r) bits: register-level run of the network. Cells hold max(m_j - a, 0) for a global base a, in blocks of g cells with a
unary code of at most 7 g bits and one tag bit; every cycle handles one item and refreshes one more block."""
import math, random, sys, time

def enc(vals): return ''.join('1' * v + '0' for v in vals)
def dec(bits, g):
    out, v = [], 0
    for b in bits:
        if b == '1': v += 1
        else:
            out.append(v); v = 0
            if len(out) == g: return out
    raise AssertionError

class Net:
    def __init__(self, r, g):
        self.r, self.g, self.blocks = r, g, r // g; assert r % g == 0
        self.mem = [('0' * g, 0)] * self.blocks; self.a = 0; self.C = [0] * (6 * g + 1); self.ptr = 0; self.longest = self.high = 0
    def load(self, B):
        bits, tag = self.mem[B]; vals = dec(bits, self.g)
        return [max(v - 1, 0) for v in vals] if tag != self.a % 2 else vals
    def store(self, B, vals):
        bits = enc(vals); assert len(bits) <= 7 * self.g; self.longest = max(self.longest, len(bits)); self.mem[B] = (bits, self.a % 2)
    def cycle(self, item=None):
        if item:
            j, lev = item; B, pos = divmod(j, self.g); vals = self.load(B); new = max(vals[pos], lev + 1 - self.a, 0); self.high = max(self.high, new)
            for k in range(vals[pos], new): self.C[k] += 1
            vals[pos] = new; self.store(B, vals)
        self.store(self.ptr, self.load(self.ptr)); self.ptr = (self.ptr + 1) % self.blocks
        if 2 * self.C[0] >= self.r: self.a += 1; self.C = self.C[1:] + [0]
    def estimate(self): return round(2 ** self.a * self.r * -math.log(1 - self.C[0] / self.r))

def level(top):
    k = 0
    while k < top and random.random() < .5: k += 1
    return k

if __name__ == '__main__':
    random.seed(int(sys.argv[1])); stop = time.time() + float(sys.argv[2]); top = 40
    err = {}; streams = 0; longest = 0; bases = 0
    while time.time() < stop:
        g = 24; r = random.choice((240, 960, 2400)); net = Net(r, g); m = [0] * r; seen = []; F = 0; goal = int(2 ** random.uniform(3, 17)); marks = {int(1.5 ** k) for k in range(60)}
        dup = random.choice((0, .3, .8))
        while F < goal:
            if seen and random.random() < dup: it = random.choice(seen)
            else:
                it = (random.randrange(r), level(top)); F += 1
                if len(seen) < 5000: seen.append(it)
                elif random.random() < .1: seen[random.randrange(5000)] = it
                m[it[0]] = max(m[it[0]], it[1] + 1); new = F in marks
                net.cycle(it)
                if new:                                              # compare with the maxima kept in full
                    a = next(t for t in range(99) if 2 * sum(x > t for x in m) < r)
                    same = a == net.a and all(net.C[k] == sum(x > a + k for x in m) for k in range(len(net.C)))
                    assert same, (r, F, a, net.a)
                    err.setdefault(r, []).append(abs(net.estimate() - F) / F)
                continue
            net.cycle(it)
        streams += 1; longest = max(longest, net.longest / g); bases = max(bases, net.a)
    print(streams, 'streams, 0 with wrong registers; longest code / g: %.2f; largest base %d' % (longest, bases))
    for r, e in sorted(err.items()): print('r = %d: %d estimates, root mean square relative error %.4f = %.2f / sqrt(r)' % (r, len(e), (sum(x * x for x in e) / len(e)) ** .5, (sum(x * x for x in e) / len(e) * r) ** .5))
