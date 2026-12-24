"""Exact spike counts of the network F_L, all layers at the same time or waiting, and the upper bound for random networks."""
from fractions import Fraction as Fr
from math import floor
import random


def fire(n, u):
    return n + (u >= n + 1)


def together(w, L, T, a=Fr(1, 2), start=0, relay=False):
    """Spike steps of o_1, ..., o_L; a = input, start = start potential of all neurons."""
    p, n, steps = 0, [[0, 0, 0, 0] for _ in range(L)], [[] for _ in range(L)]
    for t in range(1, T + 1):
        p = fire(p, a * t + start)
        x = r = a * t - p
        for l, (up, um, rel, o) in enumerate(n):
            up, um = fire(up, w * x + start), fire(um, -w * x + start)
            if relay:                                      # the relay repeats the spikes of p or of o_(l-1)
                rel = fire(rel, p if l == 0 else x)
                r = a * t - rel if l == 0 else rel
            else:
                r = x
            new = fire(o, w * r - up + um + start)
            if new > o:
                steps[l].append(t)
            n[l] = [up, um, rel, new]
            x = new
    return steps


def waiting(w, L, T, a=Fr(1, 2)):
    count = lambda u: min(max(floor(u), 0), T)
    x, out = a * T - count(a * T), []
    for _ in range(L):
        x = count(w * x - count(w * x) + count(-w * x))
        out.append(x)
    return out


def random_network(rng, size=12, T=60):
    """Largest |N_v(t) - t a_v| / e_v in a random feed-forward network with rational weights."""
    q = lambda: Fr(rng.randint(-24, 24), 8)
    W = [[q() if rng.random() < .5 else 0 for _ in range(v)] for v in range(size)]
    b, a, e, N, worst = [q() / 2 for _ in range(size)], [], [], [0] * size, 0
    for v in range(size):
        a.append(min(max(b[v] + sum(W[v][u] * a[u] for u in range(v)), 0), 1))
        e.append(1 + sum(abs(W[v][u]) * e[u] for u in range(v)))
    for t in range(1, T + 1):
        for v in range(size):
            N[v] = fire(N[v], b[v] * t + sum(W[v][u] * N[u] for u in range(v)))
            worst = max(worst, abs(N[v] - t * a[v]) / e[v])
    return worst


if __name__ == "__main__":
    rng = random.Random(0)
    for w, L in ((4, 7), (8, 4), (12, 3), (16, 3)):
        M = [w ** l // 2 ** (l + 1) for l in range(1, L + 1)]
        for relay in (False, True):
            s = together(w, L, 3 * M[-1], relay=relay)
            assert s[0] == list(range(1, 2 * M[0], 2)) and all(s[l] == list(range(1, M[l] + 1)) for l in range(1, L))
        for T in range(w // 2, w // 2 + 200):
            assert not any(waiting(w, 30, T))
        for T in range(3 * w, 3 * w + 200):
            assert max(waiting(w, 30, T, Fr(rng.randint(0, 1000), 1000))) <= 3
        print(f"w = {w}: spikes {M} instead of 0, waiting: 0")
    worst = max(random_network(rng) for _ in range(300))
    assert worst <= 1
    print(f"Theorem 3: largest error divided by the bound {float(worst):.2f}")
    for start in (0, Fr(1, 2)):
        c = [[len(s) for s in together(8, 3, 600, Fr(rng.randint(1, 999), 1000), start)] for _ in range(40)]
        print(f"w = 8, 40 random inputs, start potential {start}: median spikes per block", [sorted(x)[20] for x in zip(*c)])
