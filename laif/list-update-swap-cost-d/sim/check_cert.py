"""check_cert.py cert_*.json*: exact check of a pair certificate for list update in P^d (standard library only).

Model. A list holds, for every item, K+1 tokens: token 0 is the item, tokens 1..K are zero-width markers. Every item has a mark.
On a request to z, an action (src, mark') replaces each token (z,t) by the tokens (z,i) with src[i]=t; tokens with src[i]=-1
go to the front; the mark of z becomes mark'. Other tokens stay. Partial cost: 1 if the other item is ahead of z, plus d if
the two items change their order. e = w(item 1 first) - w(item 0 first) for the offline work function w."""
import gzip, json, sys, random, itertools
from fractions import Fraction as F

if not __debug__:
    sys.exit("run without -O: the checks are assert statements")

def norm(toks):
    "tokens of one item with nothing between them are at the same place: sort each such run"
    return tuple(t for _, run in itertools.groupby(toks, key=lambda t: t[0]) for t in sorted(run))

def move(toks, z, src):
    out = [(z, i) for i, q in enumerate(src) if q < 0]
    for it, t in toks:
        out += [(it, t)] if it != z else [(z, i) for i, q in enumerate(src) if q == t]
    return tuple(out)

def ahead(toks, a, b):
    return toks.index((a, 0)) < toks.index((b, 0))

def wf(e, z, d):
    "request to z in {0,1}: (new e, increase of the offline optimum)"
    rel = e if z == 0 else -e          # w(z second) - w(z first)
    new = min(d, rel + 1)
    return (new if z == 0 else -new), int(rel < 0)

def step(s, z, src, mark, d):
    toks, e, ms = s
    nt = norm(move(toks, z, src))
    cost = int(not ahead(toks, z, 1 - z)) + d * (ahead(toks, z, 1 - z) != ahead(nt, z, 1 - z))
    e2, inc = wf(e, z, d)
    ms2 = tuple(mark if i == z else m for i, m in enumerate(ms))
    return (nt, e2, ms2), cost, inc

def start(d, K):
    return (tuple((i, t) for i in (0, 1) for t in range(K + 1)), d, (0, 0))

def key(s):
    return "%s|%d|%d,%d" % (" ".join("%d.%d" % t for t in s[0]), s[1], *s[2])

def build(rule, d, K):
    """rule[mark] = [(src, newmark, prob)]. All states reachable with positive-probability actions, and one row per
    (state, request): (state index, inc, [(prob, cost, next index)])."""
    states = [start(d, K)]; ix = {states[0]: 0}; rows = []
    for k, s in enumerate(states):            # the list grows while we walk it
        for z in (0, 1):
            L = []
            for src, m2, pr in rule[s[2][z]]:
                if not pr: continue
                t, cost, inc = step(s, z, src, m2, d)
                if t not in ix: ix[t] = len(states); states.append(t)
                L.append((pr, cost, ix[t]))
            rows.append((k, wf(s[1], z, d)[1], L))
    return states, rows

def load(path):
    c = json.load((gzip.open if path.endswith(".gz") else open)(path))
    rule = [[(tuple(src), m2, F(p)) for src, m2, p in row] for row in c["rule"]]
    return c["d"], c["K"], rule, F(c["R"]), {k: F(v) for k, v in c["phi"].items()}

def check_rule(rule, K):
    M = len(rule)
    for row in rule:
        assert sum(p for _, _, p in row) == 1, "row does not sum to 1"
        for src, m2, p in row:
            assert p >= 0 and len(src) == K + 1 and all(-1 <= q <= K for q in src) and 0 <= m2 < M

def check_pairs(path):
    d, K, rule, R, phi = load(path)
    assert isinstance(d, int) and d >= 1 and R >= 1
    check_rule(rule, K)
    states, rows = build(rule, d, K)
    P = [phi[key(s)] for s in states]          # KeyError = certificate incomplete
    worst = max(sum(pr * (c + P[t]) for pr, c, t in L) - P[k] - R * inc for k, inc, L in rows)
    assert worst <= 0, "violated by %s" % worst
    return d, K, rule, R, phi, len(states), len(rows)

def test_wf():
    "work function step against brute force over all sequences of offline orders (move before or after any access)"
    rng = random.Random(1)
    for _ in range(600):
        d = rng.choice((1, 2, 3, 4, 6, 8, 12))
        seq = [rng.randrange(2) for _ in range(rng.randrange(1, 9))]
        if rng.random() < .5: seq = [z for z in seq[:4] for _ in range(3)][:10]      # runs, so that swaps pay
        # order = the item in front; start: item 0 in front
        best = min(sum(d * (a != b) for a, b in zip((0,) + o, o)) + sum(z != f for z, f in zip(seq, o))
                   for o in itertools.product((0, 1), repeat=len(seq)))
        e, total = d, 0
        for z in seq:
            e, inc = wf(e, z, d); total += inc
        assert total == best, (d, seq, total, best)

    # long sequences against direct dynamic programming over the two orders
    for _ in range(300):
        d = rng.choice((1, 2, 3, 4, 6, 8, 12))
        w, e, total, z = [0, d], d, 0, 0
        for _ in range(200):
            if rng.random() < .15: z = 1 - z
            v = [w[f] + (z != f) for f in (0, 1)]                  # access in order f ...
            w = [min(v[f], v[1 - f] + d) for f in (0, 1)]          # ... then possibly swap
            e, inc = wf(e, z, d); total += inc
            assert total == min(w) and e == w[1] - w[0]

def test_list(d, K, rule, R, phi, n=5, steps=1500):
    "sanity test of the lifting: the deterministic algorithm on a whole list, inequality checked after every request"
    rng = random.Random(2)
    toks = tuple((x, t) for x in range(n) for t in range(K + 1)); marks = [0] * n
    pairs = list(itertools.combinations(range(n), 2)); e = {p: d for p in pairs}
    def pstate(tk, ms, x, y):
        return (norm((int(i == y), t) for i, t in tk if i in (x, y)), e[x, y], (ms[x], ms[y]))
    z = 0
    for _ in range(steps):
        if rng.random() < .4: z = rng.randrange(n)
        old = {p: phi[key(pstate(toks, marks, *p))] for p in pairs}
        order = [i for i, t in toks if t == 0]; incs = 0
        for p in pairs:
            if z in p:
                e[p], inc = wf(e[p], p.index(z), d); incs += inc
        best = None
        for src, m2, pr in rule[marks[z]]:
            if not pr: continue
            nt = move(toks, z, src); ms = marks[:]; ms[z] = m2
            new_order = [i for i, t in nt if t == 0]
            swaps = sum((order.index(x) < order.index(y)) != (new_order.index(x) < new_order.index(y)) for x, y in pairs)
            cost = order.index(z) + d * swaps
            v = cost + sum(phi[key(pstate(nt, ms, *p))] - old[p] for p in pairs)
            if best is None or v < best[0]: best = (v, nt, ms)
        v, toks, marks = best
        assert v <= R * incs

if __name__ == "__main__":
    test_wf(); print("work function test ok")
    for path in sys.argv[1:]:
        d, K, rule, R, phi, ns, nr = check_pairs(path)
        test_list(d, K, rule, R, phi)
        print("%s OK: d=%d R=%s=%.6f states=%d inequalities=%d; 5-item list test ok" % (path, d, R, float(R), ns, nr))
