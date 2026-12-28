# Event-level test, independent of the window/level bookkeeping: the algorithm runs on real inputs (page, arrival, deadline) and is compared with
# an exact offline optimum computed over (hole pair, newest served request per hole). Random inputs, then hill climbing on 2 ALG - (2k+1) OPT.
# args: k, seed, seconds
import sys, time, random
from alg import *
INF = 10 ** 9
def pick(seed, i, options):                                 # the same tie-breaking in build and in run
    return random.Random(seed * 1000003 + i).choice(list(options))

def run(k, reqs, seed):
    V = fs(range(k + 2)); t = ('D', k, k + 1); H = {k, k + 1}; pend = {p: [] for p in V}; cost = B = i = 0
    for T in sorted({x for r in reqs for x in r[1:]}):
        for p, a, d in reqs:
            if a == T and p in H: pend[p].append(d)
        while True:
            late = sorted(p for p in H if any(d <= T for d in pend[p]))
            if not late: break
            e = late[-(seed % 2)]; t, sw, dB = pick(seed, i, steps(t, e, V)); i += 1
            for f, x in sw: pend[f] = []; assert not pend[x]
            H, _ = online(H, {}, sw); assert H == {t[1], t[2]} and valid(t, V)
            cost += len(sw); B += dB
    return cost, B

def opt(k, reqs):
    n = k + 2; pend = {p: [] for p in range(n)}                 # open requests (arrival, deadline)
    D = {(k, -1, k + 1, -1): 0}                                 # holes p < q with the arrival of the newest open request that was served
    def norm(p, e): return max([a for a, _ in pend[p] if a <= e], default=-1)
    for T in sorted({x for r in reqs for x in r[1:]}):
        for p, a, d in reqs:
            if a == T: pend[p].append((a, d))
        c = min(D.values())
        while c <= max(D.values()):                             # all swaps at time T; an evicted page was cached at time T
            for (p, ep, q, eq) in [s for s, v in D.items() if v == c]:
                for keep, ek in ((p, ep), (q, eq)):
                    for z in range(n):
                        if z == p or z == q: continue
                        ez = norm(z, T); s = (keep, ek, z, ez) if keep < z else (z, ez, keep, ek)
                        if D.get(s, INF) > c + 1: D[s] = c + 1
            c += 1
        ok = lambda p, e: all(a <= e for a, d in pend[p] if d == T)
        E = {s: v for s, v in D.items() if ok(s[0], s[1]) and ok(s[2], s[3])}
        for p in pend: pend[p] = [r for r in pend[p] if r[1] > T]
        D = {}
        for (p, ep, q, eq), v in E.items():
            s = (p, norm(p, ep), q, norm(q, eq)); D[s] = min(D.get(s, INF), v)
    return min(D.values())

def build(k, genome, seed):
    """turns genes into an input by running the algorithm: at step i a chosen hole expires; its request arrives some time after the last eviction"""
    V = fs(range(k + 2)); rng = random.Random(seed); t = ('D', k, k + 1); gone = {k: 0, k + 1: 0}; reqs = []; j = 0
    for i, (bit, late, both, extra) in enumerate(genome):
        T = 10 * (i + 1)
        if extra: reqs.append((extra[0] % (k + 2), T - 5, T + extra[1]))
        for e in (sorted(t[1:3], reverse=seed % 2 == 1) if both else [t[1 + bit]]):
            if e not in t[1:3]: continue
            a = min(T, gone[e] + 1 + (rng.randrange(T) if late else 0)) if gone[e] < T else None
            if a is None: continue
            reqs.append((e, a, T)); nt, sw, _ = pick(seed, j, steps(t, e, V)); j += 1
            for f, x in sw: gone[x] = T
            t = nt
    return reqs

if __name__ == '__main__':
    # hand-made controls for the optimum: one hole request costs 1; two hole requests at once cost 2; an old request is not served by a later look
    assert opt(2, []) == 0 and opt(2, [(2, 0, 5)]) == 1 and opt(2, [(2, 0, 5), (3, 0, 5)]) == 2 and opt(2, [(2, 1, 1), (0, 2, 2), (1, 2, 2)]) == 2
    assert opt(2, [(2, 0, 9), (0, 3, 4), (1, 5, 6)]) == 1 and opt(2, [(2, 0, 1), (0, 2, 2), (1, 2, 2), (2, 3, 4)]) == 2
    assert opt(2, [(2, 0, 1), (0, 2, 2), (1, 3, 3), (2, 4, 4), (0, 5, 5), (1, 6, 6)]) == 3
    k, seed, secs = map(int, sys.argv[1:4]); rng = random.Random(seed); T0 = time.time(); tests = climbs = 0; best = -INF; ratio = 0
    def value(reqs, s):
        global tests, best, ratio
        alg, B = run(k, reqs, s); o = opt(k, reqs); tests += 1
        assert B <= o, ('B above OPT', k, reqs, s, B, o)
        v = 2 * alg - (2 * k + 1) * o
        if v > 0: print('VIOLATION', k, 'ALG', alg, 'OPT', o, 'seed', s, reqs, flush=True)
        best = max(best, v)
        if o >= 4: ratio = max(ratio, alg / o)
        return v
    while time.time() - T0 < secs * 0.3:                        # plain random inputs with many ties
        m, span, w = rng.randrange(1, 60), rng.randrange(1, 60), rng.choice([0, 1, 3, 10, 40])
        value([(rng.randrange(k + 2), a, a + rng.randint(0, w)) for a in (rng.randrange(span) for _ in range(m))], rng.randrange(99))
    gene = lambda: (rng.randrange(2), rng.random() < .1, rng.random() < .1, (rng.randrange(99), rng.randrange(60)) if rng.random() < .1 else None)
    while time.time() - T0 < secs:                              # hill climbing
        climbs += 1; s = rng.randrange(10 ** 6); g = [gene() for _ in range(rng.randrange(4 * k, 12 * k))]; v = value(build(k, g, s), s); stale = 0
        while stale < 40 and time.time() - T0 < secs:
            h = list(g); i = rng.randrange(len(h))
            if rng.random() < .3: h[i:i + 1] = []
            else: h[i] = gene()
            if rng.random() < .3: h.insert(i, gene())
            if not h: break
            u = value(build(k, h, s), s); stale = 0 if u > v else stale + 1
            if u >= v: g, v = h, u
    print('k', k, 'seed', seed, 'inputs', tests, 'climbs', climbs, 'max of 2 ALG - (2k+1) OPT', best, 'largest ALG/OPT with OPT >= 4', round(ratio, 4), 'bound', k + .5, flush=True)
