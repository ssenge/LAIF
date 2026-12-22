"""Synchronizer for latencies that change in every round: one ring, NOR layers, three reset pulses.
Random Boolean networks N (next state of every neuron given by a NOR circuit) are simulated and compared phase by phase."""
import random, sys, time
from collections import defaultdict

def build(L, n, layers, h):
    """layers[i]: list of input lists; inputs are ('u',v) or ('y',i',g) with i' < i. h[v]: a gate ('y',i,g) with next(v) = NOR(h[v])."""
    K, d = 8 * L * L, len(layers); E = d * K; D = E + K + 10 * L
    out = defaultdict(list); thr = {}
    for i in range(D): out['c', i].append((('c', (i + 1) % D), 1)); thr['c', i] = 1
    for k in range(3): thr['k', k] = 1
    out['c', E].append((('k', 0), 1)); out['c', E + K + 3 * L].append((('k', 1), 1)); out['c', E + K + 6 * L].append((('k', 2), 1))
    def nor(name, target, inputs, base):
        r = ('r', name); thr[r] = 1
        for a in inputs: out[a].append((r, 1))
        for j in range(L + 1):
            v = ('v', name, j); thr[v] = 1
            out['c', base + 5 * L * j].append((v, 1)); out[v] += [(v, 1), (target, 1)]
            out[r].append((v, -2)); out['k', 1].append((v, -2))
        thr[target] = L + 1; out[target].append((target, L + 1))
    for i, la in enumerate(layers):
        for g, inp in enumerate(la):
            nor((i, g), ('y', i, g), inp, i * K); out['k', 2].append((('y', i, g), -(L + 1)))
    for v in range(n):
        nor(('f', v), ('u', v), [h[v]], E + 3 * L); out['k', 0].append((('u', v), -(L + 1)))
    S = sum(map(len, layers))
    assert len(thr) == 8 * (d + 1) * L * L + 10 * L + 3 + (L + 3) * (S + n)
    return out, thr, D, E

def step_sync(state, layers, h):
    val = {('u', v): s for v, s in enumerate(state)}
    for i, la in enumerate(layers):
        for g, inp in enumerate(la): val['y', i, g] = not any(val[a] for a in inp)
    return [not val[h[v]] for v in range(len(state))]

def simulate(L, n, layers, h, init, lat, phases):
    out, thr, D, E = build(L, n, layers, h)
    arr = defaultdict(lambda: defaultdict(int)); S = [('c', 0)] + [('u', v) for v in range(n) if init[v]]
    seen = [set()]; t = 0; start = [0]
    while True:
        if ('c', E + 3 * L) in S: seen.append(set()); start.append(t)
        if len(seen) > phases + 1: break
        for u in S:
            if u[0] == 'u': seen[-1].add(u[1])
        for u in S:
            for v, w in out[u]:
                l = 1 if u == v else lat(u, v, t)
                arr[t + l][v] += w
        t += 1; a = arr.pop(t, {}); S = [v for v in a if a[v] >= thr[v]]
    assert all(b - a <= L * D for a, b in zip(start, start[1:]))
    return seen[:phases + 1]

def lats(L):
    salt = random.random()
    yield 'one', lambda u, v, t: 1
    yield 'max', lambda u, v, t: L
    yield 'random', lambda u, v, t: random.randint(1, L)
    yield 'extreme', lambda u, v, t: random.choice((1, L))
    yield 'bunch', lambda u, v, t: L - t % L
    yield 'fast ring, bunched rest', lambda u, v, t: 1 if u[0] == 'c' else L - t % L
    yield 'per edge and block', lambda u, v, t: 1 + hash((u, v, t // L, salt)) % L
    yield 'spread', lambda u, v, t: 1 + (t + hash((u, v, salt))) % L

if __name__ == '__main__':
    random.seed(int(sys.argv[1])); end = time.time() + float(sys.argv[2]); runs = 0; flips = 0
    while time.time() < end:
        L = random.choice([1, 2, 2, 3, 3, 4]); n = random.randint(1, 4); d = random.randint(1, 3); layers = []
        for i in range(d):
            src = [('u', v) for v in range(n)] + [('y', a, g) for a in range(i) for g in range(len(layers[a]))]
            layers.append([random.sample(src, random.randint(0 if i == 0 else 1, min(3, len(src)))) for _ in range(random.randint(1, 4))])
        gates = [('y', i, g) for i in range(d) for g in range(len(layers[i]))]
        h = [random.choice(gates) for _ in range(n)]
        init = [random.random() < .5 for _ in range(n)]
        want = [init]
        for _ in range(4): want.append(step_sync(want[-1], layers, h))
        flips += sum(a != b for a, b in zip(want, want[1:]))
        for name, f in lats(L):
            got = simulate(L, n, layers, h, init, f, 4)
            for p in range(5): assert got[p] == {v for v in range(n) if want[p][v]}, (name, L, layers, h, init, p, got[p], want[p])
            runs += 1
            if time.time() > end + 20: break
    print(runs, 'runs, all phases right;', flips, 'phase changes in the simulated networks')
