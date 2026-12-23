"""Synchronizer for node delays: the i-th round of neuron v lasts t(v, i) seconds, 1 <= t(v, i) <= T, chosen by an adversary. A neuron adds up the spikes
that arrive in its round and fires in the last second of the round if the sum reaches its threshold. A spike sent in second s arrives in second s + 1."""
import random, sys, time
from collections import defaultdict

def circuit(maxn=3):
    """random Boolean network: layers of NOR gates over the states ('u', v) and earlier gates; h[v] computes the complement of the next state"""
    n = random.randint(1, maxn); d = random.randint(1, 3); layers = []
    for i in range(d):
        src = [('u', v) for v in range(n)] + [('y', a, g) for a in range(i) for g in range(len(layers[a]))]
        layers.append([random.sample(src, random.randint(0 if i == 0 else 1, min(3, len(src)))) for _ in range(random.randint(1, 3))])
    gates = [('y', i, g) for i in range(d) for g in range(len(layers[i]))]
    return n, layers, [random.choice(gates) for _ in range(n)], [random.random() < .5 for _ in range(n)]

def step(state, layers, h):
    val = {('u', v): s for v, s in enumerate(state)}
    for i, la in enumerate(layers):
        for g, inp in enumerate(la): val['y', i, g] = not any(val[a] for a in inp)
    return [not val[h[v]] for v in range(len(state))]

def build(T, n, layers, h, broken=''):
    G = 10 * T; K = T + 1 if broken == 'columns' else T * T + 1; d = len(layers) + 2; E = G * d
    out = defaultdict(list); thr = {}; f = lambda a: ('b', a[1]) if a[0] == 'u' else a
    def edge(a, b, w): out[a].append((b, w))
    def gate(g, inputs, tap):
        thr[g] = 1; edge(g, g, 1); edge(('c', tap), g, 1); thr['r', g] = 1; edge(('r', g), g, -2)
        for a in inputs: edge(a, ('r', g), 1)
    gap = 0 if broken == 'stagger' else G
    last = E + G + gap * (K - 1); H = last + 4 * T; D = H + 2 * G
    for a in range(D): thr['c', a] = 1; edge(('c', a), ('c', (a + 1) % D), 1)
    quick = []
    for v in range(n):
        gate(('a', v), [('u', v)], 0); gate(('b', v), [('a', v)], G); quick += [('a', v), ('b', v)]
    for i, la in enumerate(layers):
        for g, inp in enumerate(la): gate(('y', i, g), [f(a) for a in inp], G * (2 + i)); quick.append(('y', i, g))
    ws = []
    for v in range(n):
        thr['u', v] = T + 1; edge(('u', v), ('u', v), T + 1); thr['r', v] = 1; edge(h[v], ('r', v), 1)
        for j in range(K):
            w = ('w', v, j); ws.append(w); thr[w] = 1; edge(w, w, 1); edge(('c', E + G + gap * j), w, 1); edge(('r', v), w, -2); edge(w, ('u', v), 1)
    for x, tap, targets, w in ((0, E, [('u', v) for v in range(n)], T + 1), (1, H, ws, 2), (2, H + G, quick, 2)):
        thr['k', x] = 1; edge(('c', tap), ('k', x), 1)
        for a in targets: edge(('k', x), a, -w)
    assert len(thr) == D + 3 + 2 * sum(map(len, layers)) + (T * T + 7 if K == T * T + 1 else K + 6) * n
    return out, thr, D, E + G

def delays(T):
    salt = random.random(); typ = defaultdict(lambda: random.choice((1, T))); fix = defaultdict(lambda: random.randint(1, T))
    yield 'one', lambda v, s: 1
    yield 'T', lambda v, s: T
    yield 'fixed', lambda v, s: fix[v]
    yield 'fixed by type', lambda v, s: typ[v[0]]
    yield 'random', lambda v, s: random.randint(1, T)
    yield 'extreme', lambda v, s: random.choice((1, T))
    yield 'slow w, fast u', lambda v, s: T if v[0] == 'w' else 1 if v[0] in 'uc' else random.randint(1, T)
    yield 'fast w, slow u', lambda v, s: 1 if v[0] in 'wc' else T
    yield 'spread w, fast u', lambda v, s: (T if s else 1 + v[2] % T) if v[0] == 'w' and len(v) == 3 else (1 if v[0] == 'u' else T)
    yield 'w in turn', lambda v, s: (T - (s - v[2]) % T if v[0] == 'w' else 1)

def run(net, n, init, t, phases, starter):
    out, thr, D, B = net; pot = defaultdict(int); end = defaultdict(list); touched = set(); s = 0
    fire = [('c', 0)] + [('u', v) for v in range(n) if init[v]]; seen = [set()]
    if starter:                                                # one neuron fires in second 0 and starts all of these
        out = {**out, 'starter': [(a, thr[a]) for a in fire]}; fire = ['starter']
    for v in thr: end[t(v, 0)].append(v)                       # first round of v: seconds 1, ..., t
    while True:
        if ('c', B) in fire: seen.append(set())
        if len(seen) > phases + 1: return seen[:-1]
        for a in fire:
            if a[0] == 'u': seen[-1].add(a[1])
            for b, w in out[a]: pot[b] += w                    # arrives in second s + 1, always inside the current round of b
        s += 1; fire = []
        for v in end.pop(s, ()):
            if pot.pop(v, 0) >= thr[v]: fire.append(v)
            end[s + t(v, s)].append(v)

if __name__ == '__main__':
    random.seed(int(sys.argv[1])); stop = time.time() + float(sys.argv[2]); broken = sys.argv[3] if len(sys.argv) > 3 else ''
    runs = bad = 0; which = defaultdict(int); Ts = defaultdict(int)
    while time.time() < stop:
        T = random.choice((1, 2, 2, 3)); n, layers, h, init = circuit(); net = build(T, n, layers, h, broken); want = [init]
        for _ in range(3): want.append(step(want[-1], layers, h))
        for name, t in random.sample(list(delays(T)), 10):
            got = run(net, n, init, t, 3, runs % 2); ok = got == [{v for v in range(n) if w[v]} for w in want]
            assert ok or broken, (name, T, layers, h, init, got, want)
            runs += 1; bad += not ok; which[name] += not ok; Ts[T] += 1
            if time.time() > stop + 20: break
    print(broken or 'full', runs, 'runs,', bad, 'wrong', {a: b for a, b in which.items() if b}, 'runs for each T:', dict(Ts))
