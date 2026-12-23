"""Random bits in the synchronizer: a neuron rho decides once per turn, when the spike of c_0 arrives, and x_rho keeps the result until the pulse of k_2."""
import itertools, math, random, sys, time
from collections import defaultdict
from node_synchronizer import build, delays, latencies

sig = lambda s: 1 / (1 + math.exp(-s))

def lemmas():
    """exact probabilities of Lemmas A and B by enumeration"""
    for eta in (.1, .7, 1, 2.5):
        for B in (1, 2, 3, 5):
            top = math.exp(-eta * 2 ** B)
            for a in range(2 ** B):
                pr = 0
                for bits in itertools.product((0, 1), repeat=B):
                    if sum(b << i for i, b in enumerate(bits)) >= a: pr += math.prod(sig(-eta * 2 ** i) if b else 1 - sig(-eta * 2 ** i) for i, b in enumerate(bits))
                p = top + (1 - top) * pr; assert abs(p - math.exp(-eta * a)) < 1e-12
                K = 12; y = sum((p / 2) * ((1 - p) / 2) ** i for i in range(K))
                assert 0 <= sig(-eta * a) - y <= 2 ** -K + 1e-12
    print('Lemmas A and B: exact values agree')

def circuit(n, J):
    d = random.randint(1, 2); layers = []
    for i in range(d):
        src = [('u', v) for v in range(n)] + [('x', j) for j in range(J)] * 2 + [('y', a, g) for a in range(i) for g in range(len(layers[a]))]
        layers.append([random.sample(src, random.randint(1, min(3, len(src)))) for _ in range(random.randint(1, 3))])
    return layers, [random.choice([('y', i, g) for i in range(d) for g in range(len(layers[i]))]) for _ in range(n)]

def step(state, bits, layers, h):
    val = {('u', v): s for v, s in enumerate(state)} | {('x', j): b for j, b in enumerate(bits)}
    for i, la in enumerate(layers):
        for g, inp in enumerate(la): val['y', i, g] = not any(val[a] for a in inp)
    return [not val[h[v]] for v in range(len(state))]

def run(net, n, init, lam, t, lat, phases):
    out, thr, D, B = net; pot = defaultdict(int); end = defaultdict(list); due = defaultdict(list); s = 0; bits = []
    fire = [('c', 0)] + [('u', v) for v in range(n) if init[v]]; seen = [set()]
    for v in thr: end[t(v, 0)].append(v)
    while True:
        if ('c', B) in fire: seen.append(set())
        if ('c', 0) in fire: bits.append([False] * len(lam))
        if len(seen) > phases + 1: return seen[:-1], bits
        for a in fire:
            if a[0] == 'u': seen[-1].add(a[1])
            if a[0] == 'rho': assert not bits[-1][a[1]]; bits[-1][a[1]] = True
            for b, w in out[a]: due[s + (1 if a == b else lat(a, b, s))].append((b, w))
        s += 1; fire = []
        for b, w in due.pop(s, ()): pot[b] += w
        for v in end.pop(s, ()):
            x = pot.pop(v, 0)
            if (random.random() < sig(max(x - thr[v], -700)) if v[0] == 'rho' else x >= thr[v]): fire.append(v)
            end[s + t(v, s)].append(v)

if __name__ == '__main__':
    random.seed(int(sys.argv[1])); stop = time.time() + float(sys.argv[2]); lemmas(); runs = flips = 0; z = var = 0.; count = 0
    while time.time() < stop:
        T, L = random.choice([(1, 1), (2, 1), (3, 1), (1, 2), (2, 2)]); n = random.randint(1, 3); J = random.randint(1, 4); lam = [random.uniform(-1.5, 1.5) for _ in range(J)]
        layers, h = circuit(n, J); init = [random.random() < .5 for _ in range(n)]; net = build(T, n, layers, h, '', L); out, thr, D, B = net; W = 60.
        for j in range(J):
            thr['rho', j] = W - lam[j]; thr['x', j] = 1
            out['c', 0].append((('rho', j), W)); out['rho', j].append((('x', j), 1)); out['x', j].append((('x', j), 1)); out['k', 2].append((('x', j), -2))
        pairs = [(a, b) for a in delays(T) for b in latencies(L)]
        for (nt, t), (nl, lat) in random.sample(pairs, min(5, len(pairs))):
            got, bits = run(net, n, init, lam, t, lat, 4); want = [init]
            for p in range(4): want.append(step(want[-1], bits[p], layers, h))
            assert got == [{v for v in range(n) if w[v]} for w in want], (nt, nl, T, L, layers, h, init, bits, got, want)
            runs += 1; flips += sum(a != b for a, b in zip(want, want[1:]))
            for row in bits[:4]:
                for j, b in enumerate(row): z += b - sig(lam[j]); var += sig(lam[j]) * (1 - sig(lam[j])); count += 1
            if time.time() > stop: break
    print(runs, 'runs, 0 wrong;', flips, 'phase changes;', count, 'random bits, deviation of their sum from the mean in standard deviations: %.2f' % (z / var ** .5))
