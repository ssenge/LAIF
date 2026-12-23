"""Synchronizer in which k outputs share one pool, for latencies that change in every round. One phase has k turns of the ring; in turn j the states of
slot j are shown, and the last turn of a phase stores the next states."""
import random, sys, time
from collections import defaultdict
from synchronizer import step_sync, lats
from synchronizer2 import rnd

def code(p, q, k, R):
    """k polynomials of degree < R at the points 0, ..., q - 1; half of the time all pairs agree in exactly R - 1 points"""
    if k <= p and random.random() < .5:
        f = [random.randrange(p) for _ in range(R)]; roots = random.sample(range(q), R - 1); words = []
        for a in random.sample(range(p), k):
            word = []
            for c in range(q):
                g = a
                for x in roots: g = g * (c - x) % p
                word.append((c, (sum(b * c ** i for i, b in enumerate(f)) + g) % p))
            words.append(word)
    else: words = [[(c, sum(i // p ** e % p * c ** e for e in range(R)) % p) for c in range(q)] for i in random.sample(range(p ** R), k)]
    assert all(len(set(a) & set(b)) < R for i, a in enumerate(words) for b in words[:i])
    return words

def build(L, n, layers, h, k, broken='', R=2):
    q = R * L + 1; p = next(p for p in range(q, 9 * q) if all(p % a for a in range(2, p))); word = code(p, q, k, R)
    if broken == 'code': word = [word[0]] * k
    out = defaultdict(list); thr = {}; resets = defaultdict(list)
    def edge(a, b, w): out[a].append((b, w))
    def gate(g, inputs, tap, reset):
        thr[g] = 1; edge(g, g, 1); edge(('c', tap), g, 1); thr['r', g] = 1; edge(('r', g), g, -2); resets[reset].append(g)
        for a in inputs: edge(a, ('r', g), 1)
    d = len(layers); e = 2 + d; X = 6 * L * (e + 2); W = 30 * L; H = W + 5 * L * (q - 1) + R * L * L + 2 * L; Y = max(H, X + 9 * L) + 3 * L; D = Y + 7 * L
    for a in range(D): thr['c', a] = 1; edge(('c', a), ('c', (a + 1) % D), 1)
    f = lambda a: ('c1', a[1]) if a[0] == 'u' else a
    for j in range(k):
        gate(('t0', j), [('s', j)], 0, 2); gate(('t1', j), [('t0', j)], 6 * L, 2); gate(('t2', j), [('t1', j)], 12 * L, 2)
        gate(('s', j), [('t2', (j - 1) % k)], X + 6 * L, 0)
    for v in range(n):
        gate(('c0', v), [('st', v)], 0, 2); gate(('c1', v), [('c0', v)], 6 * L, 2); gate(('c2', v), [('c1', v)], 12 * L, 2)
        gate(('a', v), [('t2', v % k), ('c2', v)], 18 * L, 2)                              # turn of v, and v is on
        gate(('g1', v), [('t2', k - 1), f(h[v])], 6 * L * e, 2)                             # last turn, and next state on
        gate(('g2', v), [('t1', k - 1), ('c2', v)], 6 * L * e, 2)                       # not last turn, and state on
        gate(('g3', v), [('g1', v), ('g2', v)], 6 * L * (e + 1), 2); gate(('st', v), [('g3', v)], X + 6 * L, 0)
        thr['u', v] = q
        for b in word[v % k]: edge(('w', (v // k, b)), ('u', v), 1)
    for i, la in enumerate(layers):
        for g, inp in enumerate(la): gate(('y', i, g), [f(a) for a in inp], 6 * L * (2 + i), 2)
    pools = -(-n // k)
    for P in range(pools):
        for c in range(q):
            for y in range(p):
                b = (P, (c, y)); gate(('o', b), [('a', v) for v in range(n) if v // k == P and (c, y) in word[v % k]], 24 * L, 2)
                gate(('w', b), [('o', b)], W + (0 if broken == 'stagger' else 5 * L * c), 1)
    for x, tap in ((0, X), (1, H), (2, Y)):
        thr['k', x] = 1; edge(('c', tap), ('k', x), 1)
        for g in resets[x]: edge(('k', x), g, -2)
    assert len(thr) == D + 3 + 8 * k + 17 * n + 2 * sum(map(len, layers)) + 4 * p * q * pools
    return out, thr, D

def run(net, n, init, lat, k, phases):
    out, thr, D = net; arr = defaultdict(lambda: defaultdict(int)); S = [('c', 0), ('s', 0)] + [('st', v) for v in range(n) if init[v]]
    seen = [set()]; t = turns = 0
    while True:
        if t and ('c', 0) in S:
            turns += 1
            if turns % k == 0: seen.append(set())
            if turns == k * phases: return seen[:-1]
        for a in S:
            if a[0] == 'u': seen[-1].add(a[1])
            for b, w in out[a]: arr[t + (1 if a == b else lat(a, b, t))][b] += w
        t += 1; x = arr.pop(t, {}); S = [a for a in x if x[a] >= thr[a]]

if __name__ == '__main__':
    random.seed(int(sys.argv[1])); end = time.time() + float(sys.argv[2]); broken = sys.argv[3] if len(sys.argv) > 3 and sys.argv[3] != 'large' else ''
    large = 'large' in sys.argv; sizes = defaultdict(int)
    runs = bad = flips = 0; ks = defaultdict(int)
    while time.time() < end:
        L, R = random.choice([(2, 3), (3, 3), (4, 2), (5, 2), (4, 3)] if large else [(2, 2), (2, 2), (3, 2)]); n, layers, h, init = rnd(5); k = random.randint(1, n); P = 4; want = [init]
        for _ in range(P - 1): want.append(step_sync(want[-1], layers, h))
        flips += sum(a != b for a, b in zip(want, want[1:])); net = build(L, n, layers, h, k, broken, R); ks[k] += 1
        for name, f in [('pile', lambda a, b, t: L - t % L if b[0] == 'u' else random.randint(1, L)), *lats(L)]:
            got = run(net, n, init, f, k, P); ok = got == [{v for v in range(n) if w[v]} for w in want]
            assert ok or broken, (name, L, k, layers, h, init, got, want)
            runs += 1; bad += not ok; sizes[L, R] += 1
            if time.time() > end + 20: break
    print(broken or 'full', runs, 'runs,', bad, 'wrong;', flips, 'phase changes; networks for each k:', dict(ks), 'runs for each (L, R):', dict(sizes))
