"""Synchronizer with 2 neurons for each gate and L+7 for each simulated neuron, for latencies that change in every round.
The circuit reads a copy of the states, made by two layers of gates, so that new states cannot disturb it while they are written."""
import random, sys, time
from collections import defaultdict
from synchronizer import step_sync, lats

class Net:
    def __init__(s, L): s.L, s.out, s.thr = L, defaultdict(list), {}
    def edge(s, a, b, w): s.out[a].append((b, w))
    def ring(s, D):
        s.D = D
        for q in range(D): s.thr['c', q] = 1; s.edge(('c', q), ('c', (q + 1) % D), 1)
    def latch(s, a, t=1): s.thr[a] = t; s.edge(a, a, t)
    def quick(s, g, inputs, tap):            # g = NOR(inputs), valid 6L positions after the tap
        r = ('r', g); s.latch(g); s.thr[r] = 1; s.edge(('c', tap), g, 1); s.edge(r, g, -2)
        for a in inputs: s.edge(a, r, 1)
    def reset(s, k, tap, targets, w):
        s.thr[k] = 1; s.edge(('c', tap), k, 1)
        for a in targets: s.edge(k, a, -w)

def build_A(L, n, layers, h):
    N = Net(L); d = len(layers); E = 6 * L * d; K = 8 * L * L; N.ring(E + K + 10 * L); gates = []
    for i, la in enumerate(layers):
        for g, inp in enumerate(la): N.quick(('y', i, g), inp, 6 * L * i); gates.append(('y', i, g))
    ws = []
    for v in range(n):
        N.latch(('u', v), L + 1); r = ('r', 'f', v); N.thr[r] = 1; N.edge(h[v], r, 1)
        for j in range(L + 1):
            w = ('w', v, j); ws.append(w); N.latch(w); N.edge(('c', E + 3 * L + 5 * L * j), w, 1); N.edge(r, w, -2); N.edge(w, ('u', v), 1)
    N.reset(('k', 0), E, [('u', v) for v in range(n)], L + 1)
    N.reset(('k', 1), E + K + 3 * L, ws, 2); N.reset(('k', 2), E + K + 6 * L, gates, 2)
    assert len(N.thr) == 8 * L * L + 6 * d * L + 10 * L + 3 + 2 * len(gates) + (L + 3) * n
    return N, E + 3 * L

def with_copy(n, layers, h):
    """Two layers in front: ('y',0,v) = NOT u_v and ('y',1,v) = NOT NOT u_v; the circuit reads the second one."""
    f = lambda a: ('y', 1, a[1]) if a[0] == 'u' else ('y', a[1] + 2, a[2])
    return [[[('u', v)] for v in range(n)], [[('y', 0, v)] for v in range(n)]] + [[[f(a) for a in inp] for inp in la] for la in layers], [f(a) for a in h]

def simulate(N, n, init, mark, lat, phases, cap=10**9):
    arr = defaultdict(lambda: defaultdict(int)); S = [('c', 0)] + [('u', v) for v in range(n) if init[v]]
    seen = [set()]; t = 0
    while True:
        if mark(S): seen.append(set())
        if len(seen) > phases + 1: return seen[:phases + 1]
        for a in S:
            if a[0] == 'u': seen[-1].add(a[1])
            for b, w in N.out[a]:
                l = 1 if a == b else lat(a, b, t)
                arr[t + l][b] += w
        t += 1; x = arr.pop(t, {}); S = [a for a in x if x[a] >= N.thr[a]]

def rnd(maxn=4):
    n = random.randint(1, maxn); d = random.randint(1, 4); layers = []
    for i in range(d):
        src = [('u', v) for v in range(n)] + [('y', a, g) for a in range(i) for g in range(len(layers[a]))]
        layers.append([random.sample(src, random.randint(0 if i == 0 else 1, min(3, len(src)))) for _ in range(random.randint(1, 4))])
    gates = [('y', i, g) for i in range(d) for g in range(len(layers[i]))]
    return n, layers, [random.choice(gates) for _ in range(n)], [random.random() < .5 for _ in range(n)]

if __name__ == '__main__':
    copy = 'nocopy' not in sys.argv; random.seed(int(sys.argv[1])); end = time.time() + float(sys.argv[2]); runs = bad = 0; big = defaultdict(int)
    while time.time() < end:
        L = random.choice([1, 2, 2, 3, 3, 4, 5]); n, layers, h, init = rnd(); want = [init]
        for _ in range(4): want.append(step_sync(want[-1], layers, h))
        N, B = build_A(L, n, *(with_copy(n, layers, h) if copy else (layers, h)))
        for name, f in lats(L):
            got = simulate(N, n, init, lambda S: ('c', B) in S, f, 4)
            ok = all(got[p] == {v for v in range(n) if want[p][v]} for p in range(5))
            assert ok or not copy, (name, L, layers, h, init, got, want)
            runs += 1; bad += not ok
        big[L] += 1
    print(runs, 'runs,', bad, 'wrong; networks for each L:', dict(big))
