"""The threshold q = 2L + 1 of the outputs in parallel_not.py cannot be lowered to 2L: latencies for which 2L spikes reach an output that must not fire."""
from parallel_not import build, run

def lats(L, D, W):
    """Ring spikes need 1 round. The inhibition of a pool neuron avoids the L rounds after its start. All other spikes arrive in rounds divisible by L."""
    def lat(a, b, t):
        if a[0] == b[0] == 'c': return 1
        if a[0] == 'r' and b[0] == 'w':
            T = t - (t - W - 5 * L * b[1][0]) % D                 # last round with the token at the base of b
            starts = [x + L - x % L for x in (T, T + D)]
            return 1 if any(P - L <= t < P for P in starts) else L
        return L - t % L
    return lat

for L in (2, 3, 4):
    q = 2 * L + 1; n = {2: 7, 3: 9, 4: 13}[L]
    for thr in (q, q - 1):
        net = build(L, n); wrong = 0
        for i in range(n): net[1]['z', i] = thr
        for k in range(3):                                        # all inputs on except k
            on = set(range(n)) - {k}; wrong += bool(run(net, L, on, n, lats(L, net[2], 30 * L), k + 1) & on)
        assert (wrong > 0) == (thr < q)
        print(f'L = {L}, threshold {thr}: an output with its input on fires in {wrong} of 3 runs')
