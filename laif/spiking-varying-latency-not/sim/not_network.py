"""Runs the NOT network with 5L^2+L+5 neurons besides x under random and extreme latencies that change in every round."""
import random, sys
from collections import defaultdict

def run(L, on, later, lat, R):
    D, C = 5 * L, 5 * L * L
    out = defaultdict(list)
    for i in range(C): out['c', i].append((('c', i + 1), 1))
    for j in range(L + 1):
        out['c', D * j].append((('v', j), 1)); out['v', j] += [(('v', j), 1), ('z', 1)]; out['r'].append((('v', j), -2))
    out['x'].append(('m', 1)); out['m'] += [('m', 1), ('r', 1)]
    arr = defaultdict(lambda: defaultdict(int)); peak = 0
    for t in range(R):
        a = arr.pop(t, {})
        S = [u for u in a if a[u] >= (L + 1 if u == 'z' else 1)]
        peak = max(peak, a.get('z', 0))
        if t == 0: S = [('c', 0)]
        if on and (t == 0 or later(t)): S.append('x')
        if 'z' in S: return True, t, peak
        for u in S:
            for v, w in out[u]:
                l = 1 if u == v else lat(u, v, t); assert 1 <= l <= L
                arr[t + l][v] += w
    return False, R, peak

def bunch(L, M):            # spikes to z are collected, chain fast, inhibition late
    def f(u, v, t):
        if v == 'z': return L - t % L
        if u == 'r': return L - t % L
        return 1 if u[0] == 'c' else L
    return f
random.seed(1)
for L in range(1, 8):
    N = 5 * L**3 + 5 * L * L + 8 * L + 50
    lats = [lambda u, v, t: 1, lambda u, v, t: L, lambda u, v, t: random.randint(1, L), bunch(L, 0),
            lambda u, v, t: random.choice((1, L)), lambda u, v, t: L - t % L, lambda u, v, t: 1 + t % L]
    pk = 0
    for f in lats:
        off = run(L, 0, None, f, N); assert off[0], (L, 'off')
        for later in (lambda t: False, lambda t: True, lambda t: random.random() < .3):
            on = run(L, 1, later, f, N); assert not on[0], (L, 'on'); pk = max(pk, on[2])
    print(L, 5 * L * L + L + 5, 'neurons, largest number of spikes at z with x = 1:', pk, 'threshold', L + 1)
