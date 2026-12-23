"""Synchronizer for round lengths up to T and edge latencies up to L in which k outputs share one pool. One phase has k turns of the ring; in turn j the
states of slot j are shown, and the last turn of a phase stores the next states."""
import random, sys, time
from collections import defaultdict
from node_synchronizer import circuit, step, delays, latencies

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

def build(T, L, n, layers, h, k, broken='', R=2):
    A = T + L - 1; G = 10 * A; q = 2 * R * T * A; p = next(p for p in range(q, 2 * q) if all(p % a for a in range(2, p))); word = code(p, q, k, R)
    if broken == 'code': word = [word[0]] * k
    out = defaultdict(list); thr = {}; resets = defaultdict(list)
    def edge(a, b, w): out[a].append((b, w))
    def gate(g, inputs, tap, reset):
        thr[g] = 1; edge(g, g, 1); edge(('c', tap), g, 1); thr['r', g] = 1; edge(('r', g), g, -2); resets[reset].append(g)
        for a in inputs: edge(a, ('r', g), 1)
    d = len(layers); e = d + 2; X = G * (e + 2); H = G * (q + 4) + 5 * A; Y = max(H, X + G) + G; D = Y + G
    for a in range(D): thr['c', a] = 1; edge(('c', a), ('c', (a + 1) % D), 1)
    f = lambda a: ('c1', a[1]) if a[0] == 'u' else a
    for j in range(k):
        gate(('t0', j), [('s', j)], 0, 2); gate(('t1', j), [('t0', j)], G, 2); gate(('t2', j), [('t1', j)], 2 * G, 2)
        gate(('s', j), [('t2', (j - 1) % k)], X + G, 0)
    for v in range(n):
        gate(('c0', v), [('st', v)], 0, 2); gate(('c1', v), [('c0', v)], G, 2); gate(('c2', v), [('c1', v)], 2 * G, 2)
        gate(('a', v), [('t2', v % k), ('c2', v)], 3 * G, 2)                                # turn of v, and v is on
        gate(('g1', v), [('t2', k - 1), f(h[v])], G * e, 2)                                 # last turn, and next state on
        gate(('g2', v), [('t1', k - 1), ('c2', v)], G * e, 2)                               # not last turn, and state on
        gate(('g3', v), [('g1', v), ('g2', v)], G * (e + 1), 2); gate(('st', v), [('g3', v)], X + G, 0)
        thr['u', v] = R * A + 1
        for c, y in word[v % k]: edge(('w', (v // k, y), c), ('u', v), 1)
    for i, la in enumerate(layers):
        for g, inp in enumerate(la): gate(('y', i, g), [f(a) for a in inp], G * (2 + i), 2)
    pools = -(-n // k)
    for P in range(pools):
        for c in range(q):
            for y in range(p):
                b = ((P, y), c); gate(('o', *b), [('a', v) for v in range(n) if v // k == P and (c, y) in word[v % k]], 4 * G, 2)
                gate(('w', *b), [('o', *b)], 5 * G + (0 if broken == 'stagger' else G * c), 1)
    for x, tap in ((0, X), (1, H), (2, Y)):
        thr['k', x] = 1; edge(('c', tap), ('k', x), 1)
        for g in resets[x]: edge(('k', x), g, -2)
    assert len(thr) == D + 3 + 8 * k + 17 * n + 2 * sum(map(len, layers)) + 4 * p * q * pools
    return out, thr

def run(net, n, init, t, lat, k, phases):
    """the rounds of a neuron without spikes for more than T seconds are not followed; its next round begins 0 to T - 1 seconds before the next spike"""
    out, thr = net; pot = defaultdict(int); end = {}; todo = defaultdict(set); due = defaultdict(list); s = turns = 0
    fire = [('c', 0), ('s', 0)] + [('st', v) for v in range(n) if init[v]]; seen = [set()]
    while True:
        if s and ('c', 0) in fire:
            turns += 1
            if turns == k * phases: return seen
            if turns % k == 0: seen.append(set())
        for a in fire:
            if a[0] == 'u': seen[-1].add(a[1])
            for b, w in out[a]: due[s + (1 if a == b else lat(a, b, s))].append((b, w))
        s += 1; fire = []
        for b, w in due.pop(s, ()):
            pot[b] += w; e = end.get(b, 0)                     # e: last second of the latest round that is known
            if s - e > 40 and e: e = s - 1 - random.randrange(t(b, s))
            while e < s: e += t(b, e)
            end[b] = e; todo[e].add(b)
        for v in todo.pop(s, ()):
            if pot.pop(v, 0) >= thr[v]: fire.append(v)

if __name__ == '__main__':                                     # <seed> <seconds> [code | stagger]
    random.seed(int(sys.argv[1])); stop = time.time() + float(sys.argv[2]); broken = sys.argv[3] if len(sys.argv) > 3 else ''
    runs = bad = flips = 0; sizes = defaultdict(int); P = 3
    adverse = [(('fast u', lambda v, s: 1 if v[0] in 'uw' else T), 0), (('slow u, fast w', lambda v, s: T if v[0] == 'u' else 1), 0), (('slow w, fast u', lambda v, s: T if v[0] == 'w' else 1), 0)]
    pile = ('pile', lambda a, b, s: L - s % L if b[0] == 'u' else random.randint(1, L))
    while time.time() < stop:
        T, L = random.choice([(1, 2), (2, 1), (2, 1), (2, 2)]); n, layers, h, init = circuit(4); k = random.randint(1, n); want = [init]
        for _ in range(P - 1): want.append(step(want[-1], layers, h))
        flips += sum(a != b for a, b in zip(want, want[1:])); net = build(T, L, n, layers, h, k, broken)
        ts = [a for a, _ in adverse] + list(delays(T)); ls = [pile, *latencies(L)]
        for _ in range(5):
            (nt, t), (nl, lat) = random.choice(ts), random.choice(ls)
            got = run(net, n, init, t, lat, k, P); ok = got == [{v for v in range(n) if w[v]} for w in want]
            assert ok or broken, (nt, nl, T, L, k, layers, h, init, got, want)
            runs += 1; bad += not ok; sizes[T, L, k] += 1
            if time.time() > stop: break
    print(broken or 'full', runs, 'runs,', bad, 'wrong;', flips, 'phase changes; runs for each (T, L, k):', dict(sorted(sizes.items())))
