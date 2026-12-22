"""n NOT gates with O(n + L^2) neurons for latencies that change in every round: the outputs take turns and share one pool through a code.
Output i reads one pool neuron in each of 2L+1 columns; the sets of two outputs share at most one neuron."""
import random, sys, time
from collections import defaultdict
from synchronizer import lats

def build(L, n, broken=''):
    q = 2 * L + 1; p = next(p for p in range(q, 9 * q) if all(p % a for a in range(2, p))); assert n <= p * p
    word = [[(c, (i // p * c + i) % p) for c in range(q)] for i in range(n)]      # lines: two share at most one point
    if broken == 'code': word = [word[0]] * n
    assert broken or all(len(set(a) & set(b)) <= 1 for i, a in enumerate(word) for b in word[:i])
    out = defaultdict(list); thr = {}
    def edge(a, b, w): out[a].append((b, w))
    def gate(g, inputs, tap):
        thr[g] = 1; edge(g, g, 1); edge(('c', tap), g, 1); thr['r', g] = 1; edge(('r', g), g, -2)
        for a in inputs: edge(a, ('r', g), 1)
    W = 30 * L; step = 0 if broken == 'stagger' else 5 * L; H = W + 5 * L * (q - 1) + 2 * L * L + 2 * L; D = H + 10 * L
    for a in range(D): thr['c', a] = 1; edge(('c', a), ('c', (a + 1) % D), 1)
    for i in range(n):
        thr['X', i] = 1; edge(('x', i), ('X', i), 1); edge(('X', i), ('X', i), 1)
        gate(('t0', i), [('s', i)], 0); gate(('t1', i), [('t0', i)], 6 * L); gate(('t2', i), [('t1', i)], 12 * L)
        gate(('a', i), [('t2', i), ('X', i)], 18 * L)                             # on in turn i if input i is off
        gate(('s', i), [('t2', (i - 1) % n)], 36 * L)                             # next turn
        thr['z', i] = q
        for j in word[i]: edge(('w', j), ('z', i), 1)
    for c in range(q):
        for y in range(p):
            gate(('o', (c, y)), [('a', i) for i in range(n) if (c, y) in word[i]], 24 * L); gate(('w', (c, y)), [('o', (c, y))], W + step * c)
    for k, tap, kinds in ((0, W, 's'), (1, H, 'w'), (2, H + 3 * L, ('t0', 't1', 't2', 'a', 'o'))):
        thr['k', k] = 1; edge(('c', tap), ('k', k), 1)
        for a in list(thr):
            if a[0] in kinds: edge(('k', k), a, -2)
    assert len(thr) == D + 3 + 12 * n + 4 * p * q
    return out, thr, D

def run(net, L, on, n, lat, turns):
    out, thr, D = net; arr = defaultdict(lambda: defaultdict(int)); fired = set(); t = passed = 0
    S = [('c', 0), ('s', 0)] + [('x', i) for i in on]
    while passed <= turns:
        for a in S:
            if a[0] == 'z': fired.add(a[1])
            for b, w in out[a]: arr[t + (1 if a == b else lat(a, b, t))][b] += w
        t += 1; x = arr.pop(t, {}); S = [a for a in x if x[a] >= thr[a]] + [('x', i) for i in on if random.random() < .2]
        passed += ('c', 0) in S
    return fired

if __name__ == '__main__':
    random.seed(int(sys.argv[1])); end = time.time() + float(sys.argv[2]); broken = sys.argv[3] if len(sys.argv) > 3 else ''; runs = bad = 0; sizes = set()
    def pile(L):      # all pool spikes to an output arrive together as far as possible
        return 'pile', lambda a, b, t: L - t % L if b[0] == 'z' else random.randint(1, L)
    while time.time() < end:
        L = random.choice([2, 2, 3]); n = random.randint(1, 7); on = {i for i in range(n) if random.random() < random.choice((.2, .5, .8))}
        net = build(L, n, broken); sizes.add((L, n))
        for name, f in [pile(L), *lats(L)]:
            got = run(net, L, on, n, f, n + 1); ok = got == set(range(n)) - on
            assert ok or broken, (name, L, n, on, got)
            runs += 1; bad += not ok
            if time.time() > end + 15: break
    print(broken or 'full', runs, 'runs,', bad, 'wrong;', len(sizes), 'pairs (L, n)')
