"""Checks for networks of threshold gates with fixed edge latencies in 1..L (self-loops have latency 1).

lower: for random networks, the latency choice of Theorem 1 makes the output fire by round n, or no latencies do.
sync:  the ring synchronizer of Theorem 2 reproduces random synchronous networks round by round.
Usage: check.py lower|sync <seed> <seconds>
"""
import random, sys, time


class Net:
    """Gates 0..n-1; w[v] = {u: weight}; gate v fires iff its potential is at least b[v]."""
    def __init__(self):
        self.w, self.b = [], []

    def gate(self, b, w=None):
        self.w.append(dict(w or {})); self.b.append(b)
        return len(self.b) - 1

    def run(self, lat, start, T, forced=lambda t: ()):
        """Yields the set of gates that fire in rounds 0..T; `start` fires in round 0, forced(t) are input spikes."""
        n = len(self.b)
        out = [[] for _ in range(n)]
        for v in range(n):
            for u, x in self.w[v].items():
                out[u].append((v, x, 1 if u == v else lat[u, v]))
        pot = [dict() for _ in range(T + 1)]
        fired = set(start)
        for t in range(T + 1):
            if t:
                fired = {v for v, p in pot[t].items() if p >= self.b[v]}
                pot[t] = None
                fired |= set(forced(t))
            yield fired
            for u in fired:
                for v, x, l in out[u]:
                    if t + l <= T:
                        pot[t + l][v] = pot[t + l].get(v, 0) + x


def worst_latencies(net, x, y):
    """Latencies under which y first fires in round |F| <= n, or None if y never fires for any latencies."""
    first, lat = {x: 0}, {}
    while y not in first:
        F = list(first)
        cand = [v for v in range(len(net.b)) if v not in first
                and sum(max(net.w[v].get(u, 0), 0) for u in F) >= net.b[v]]
        if not cand:
            return None
        v = y if y in cand else random.choice(cand)
        t = len(F)
        for u in F:                       # first spikes of excitatory neighbours arrive together in round t
            if u in net.w[v]:
                lat[u, v] = t - first[u] + (net.w[v][u] < 0)
        first[v] = t
    T = first[y]
    for v in range(len(net.b)):
        for u in net.w[v]:
            if u != v and (u, v) not in lat:
                lat[u, v] = T + 1
    return lat, first


def lower(rng, stop):
    cnt = none = late = 0
    while time.time() < stop:
        n = rng.randint(2, 9)
        net = Net(); net.gate(10 ** 9)    # gate 0 is the input x, which fires only in round 0
        sign = [rng.choice((1, 1, -1)) for _ in range(n + 1)]; sign[0] = 1
        for v in range(1, n + 1):
            net.gate(rng.randint(1, 5), {u: sign[u] * rng.randint(1, 4) for u in range(n + 1) if rng.random() < .45})
        r = worst_latencies(net, 0, n)
        cnt += 1
        if r is None:                     # then no latencies make y fire
            none += 1
            for _ in range(3):
                lat = {(u, v): rng.randint(1, 4) for v in range(n + 1) for u in net.w[v] if u != v}
                assert all(n not in f for f in net.run(lat, [0], 60))
            continue
        lat, first = r
        assert max(lat.values()) <= n + 1
        got = {}
        for t, f in enumerate(net.run(lat, [0], first[n])):
            for v in f: got.setdefault(v, t)
        assert got == first and got[n] <= n, (got, first)
        sync = next((t for t, f in enumerate(net.run({k: 1 for k in lat}, [0], 600)) if n in f), None)
        late += sync is None or sync > n
    print(f"lower: {cnt} networks, output unreachable in {none}, later than n (or never) with unit latencies in {late}")


def synchronize(w, b, inputs, L):
    """Theorem 2. w, b: synchronous network (integer weights), `inputs`: its input neurons."""
    n, net = len(b), Net()
    M = 4 * (4 * L)                       # ring with four taps, 4L gates apart
    ring = [net.gate(1) for _ in range(M)]
    for i in range(M): net.w[ring[i]][ring[i - 1]] = 1
    tap = [ring[4 * L * j] for j in range(4)]
    rA, rC = net.gate(1, {tap[1]: 1}), net.gate(1, {tap[3]: 1})   # inhibitors
    v0 = [net.gate(1) for _ in range(n)]
    mst = [net.gate(1, {v0[v]: 1, rC: -2}) for v in range(n)]
    slv = [net.gate(2, {mst[v]: 1, tap[2]: 1, rA: -4}) for v in range(n)]
    for v in range(n):
        net.w[mst[v]][mst[v]] = 1; net.w[slv[v]][slv[v]] = 2
    inh = {u for v in range(n) for u, x in w[v].items() if x < 0}
    rep = {u: net.gate(1, {slv[u]: 1}) if u in inh else slv[u] for u in range(n)}
    for v in range(n):
        if v in inputs:
            net.b[v0[v]] = 10 ** 9; continue
        W = 1 + sum(abs(x) for x in w[v].values())
        net.b[v0[v]] = b[v] + W
        net.w[v0[v]] = {rep[u]: x for u, x in w[v].items()}; net.w[v0[v]][tap[0]] = W
    return net, v0, tap[0], ring[1]


def sync(rng, stop):
    cnt = 0
    while time.time() < stop:
        L, n, R = rng.randint(1, 5), rng.randint(1, 6), 8
        sign = [rng.choice((1, -1)) for _ in range(n)]
        w = [{u: sign[u] * rng.randint(1, 3) for u in range(n) if rng.random() < .6} for _ in range(n)]
        b = [rng.randint(0, 3) for _ in range(n)]
        inputs = {v for v in range(n) if rng.random() < .3}
        const = {v for v in inputs if rng.random() < .3}       # these fire in every round
        X = [const | {v for v in inputs if rng.random() < .5} for _ in range(R + 9)]
        hist = [{v for v in range(n) if v not in inputs and rng.random() < .5} | X[0]]
        for p in range(1, R + 1):
            hist.append(X[p] | {v for v in range(n) if v not in inputs
                                and sum(x for u, x in w[v].items() if u in hist[-1]) >= b[v]})
        net, v0, tap, begin = synchronize(w, b, inputs, L)
        assert len(net.b) <= 4 * n + 16 * L + 2
        mode = rng.randrange(3)
        lat = {(u, v): (rng.randint(1, L), rng.choice((1, L)), 1)[mode] for v in range(len(net.b)) for u in net.w[v]}
        phase, seen = [set()], {}

        def forced(t):
            """Input spikes: value of round p in one random round (and maybe more) of the first L + 1 rounds of phase p."""
            if seen.get("next") == t:
                seen["p"] = seen.get("p", 0) + 1
                seen["at"] = {v: {t + rng.randint(0, L), t + rng.randint(0, L)} for v in X[min(seen["p"], R + 8)]}
            return [v0[v] for v in const] + [v0[v] for v, a in seen.get("at", {}).items() if t in a]

        ring_last = next(iter(net.w[tap]))                     # the gate before P_0; its spike announces the next phase
        for t, f in enumerate(net.run(lat, [begin] + [v0[v] for v in hist[0]], 16 * L * L * (R + 1) + L, forced)):
            if ring_last in f: seen["next"] = t + lat[ring_last, tap]
            if tap in f: phase.append(set())
            phase[-1] |= {v for v in range(n) if v0[v] in f}
        # a gate may fire in the round after the pulse at the earliest, so phase p holds exactly round p
        assert len(phase) > R and phase[:R + 1] == hist, (L, phase[:R + 1], hist)
        cnt += 1
    print(f"sync: {cnt} random networks, {R} rounds each, all equal to the synchronous execution")


rng = random.Random(int(sys.argv[2])); random.seed(int(sys.argv[2]))
{"lower": lower, "sync": sync}[sys.argv[1]](rng, time.time() + float(sys.argv[3]))
