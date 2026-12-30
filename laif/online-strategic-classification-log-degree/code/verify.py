"""Numerical and exact checks for proof.md. Standard library only, fixed seeds, one core."""
import itertools
import math
import random
from fractions import Fraction as Fr

ln = math.log
failed = 0


def report(ok, text):
    global failed
    failed += not ok
    print(("ok   " if ok else "FAIL ") + text)


# ---------- Upper bound: one-round inequality (Lemma 2) ----------
def one_round():
    """largest value of error * qL / gain over a grid, for Delta >= 2 and for lam = 0"""
    ws = [10 ** (-9 * i / 500) for i in range(501)]
    ws += [1 - 10 ** (-14 * i / 500) for i in range(1, 501)]
    best = {}
    for i in range(61):
        q = 10 ** (-14 + (14 + math.log10(0.25)) * i / 60)
        for D in (2, 3, 4, 8, 30, 1e3, 1e6, 1e12, None):
            lam = 1 / D if D else 0.0
            L = min(ln(1 / q), ln(D)) if D else ln(1 / q)
            for w in ws:
                b = 1 - w
                if b + lam * w <= 0:
                    continue
                g = -math.log1p(-(1 - lam) * w)
                for y, err, upd in ((1, w * w, q + (1 - q) * w * w),
                                    (-1, 1 - b * b, q + (1 - q) * b * b)):
                    r = (1 - q) * err * q * L / (upd * g)
                    key = (y, D is None)
                    best[key] = max(best.get(key, 0), r)
    return best


b = one_round()
report(max(b.values()) <= 20, "Lemma 2, max of error*q*L/gain on a grid: %.4f (need <= 20)" % max(b.values()))
qs = [10 ** (-12 + (12 + math.log10(0.25)) * i / 2000) for i in range(2001)]
report(max(math.sqrt(q) * ln(1 / q) for q in qs) <= 0.74, "Lemma 2, max of sqrt(q) ln(1/q): %.4f (need <= 0.74)"
       % max(math.sqrt(q) * ln(1 / q) for q in qs))
report(max(q * ln(1 / q) for q in qs) * 64 / 3 <= 20, "Lemma 2, max of (64/3) q ln(1/q): %.4f (need <= 20)"
       % (64 / 3 * max(q * ln(1 / q) for q in qs)))
bad = 0
for i in range(200):
    y = 24 * 10 ** (i / 10)                     # y = T/(d ln Delta)
    for j in range(200):
        lD = ln(2) * 10 ** (j / 40)             # ln Delta
        l = min(lD, ln(y))
        q = 1 / math.sqrt(y * l)
        bad += not (q <= 0.25 and min(ln(1 / q), lD) >= l / 2)
report(bad == 0, "Theorem 1, choice of q: q <= 1/4 and L >= l/2, violations: %d" % bad)


# ---------- Upper bound: the algorithm itself on random graphs ----------
def ldim(V, memo={}):
    if len(V) < 2:
        return len(V) - 1
    if V not in memo:
        best = 0
        for x in range(len(next(iter(V)))):
            a = frozenset(h for h in V if h[x])
            if a and a != V:
                best = max(best, 1 + min(ldim(a), ldim(V - a)))
        memo[V] = best
    return memo[V]


def soa(V, m):
    out = []
    for x in range(m):
        a = frozenset(h for h in V if h[x])
        out.append(int(len(V) > 0 and ldim(a) >= ldim(V - a)))
    return tuple(out)


def play_algorithm():
    rng = random.Random(1)
    bad = rounds = 0
    worst = 0
    for _ in range(60):
        m = rng.randint(4, 7)
        N = [{i} for i in range(m)]
        for i in range(m):
            for j in range(i):
                if rng.random() < 0.4:
                    N[i].add(j)
                    N[j].add(i)
        D = max(2, max(len(s) - 1 for s in N))
        lam = 1 / D
        H = frozenset(tuple(int(rng.random() < 0.35) for _ in range(m)) for _ in range(rng.randint(3, 8)))
        d = ldim(H)
        if d < 1:
            continue
        target = rng.choice(sorted(H))
        q = rng.choice([0.02, 0.1, 0.25])
        L = min(ln(1 / q), ln(D))
        cache = {}

        def h(V):
            if V not in cache:
                cache[V] = soa(V, m)
            return cache[V]

        pos = lambda f, x: any(f[v] for v in N[x])
        E = [(H, 1.0, 0)]
        for _ in range(40):
            W = sum(w for _, w, _ in E)
            agents = [(x, int(pos(target, x))) for x in range(m)]
            frac = lambda o: sum(w for V, w, _ in E if pos(h(V), o[0]) != o[1]) / W
            x, y = max(agents, key=lambda o: (frac(o), rng.random()))
            om = frac((x, y))
            err = neg = 0
            for (V, w, _), (U, u, _) in itertools.product(E, E):
                p = pos([s | t for s, t in zip(h(V), h(U))], x)
                err += w * u * (p != y)
                neg += w * u * (not p)
            err /= W * W
            neg /= W * W
            want = (om ** 2, om ** 2) if y else (1 - (1 - om) ** 2, (1 - om) ** 2)
            bad += abs(err - want[0]) + abs(neg - want[1]) > 1e-9
            new = []
            for V, w, depth in E:
                if pos(h(V), x) == y:
                    new.append((V, w, depth))
                    continue
                kids = [(v, 1) for v in N[x]] if y else [(min(v for v in N[x] if h(V)[v]), 0)]
                new += [(frozenset(g for g in V if g[v] == lab), lam * w / len(kids), depth + 1) for v, lab in kids]
            W2 = sum(w for _, w, _ in new)
            bad += abs(W2 - W * (1 - om + lam * om)) > 1e-9 * W
            if om > 1e-12:
                worst = max(worst, (1 - q) * err * q * L / ((q + (1 - q) * neg) * ln(W / W2)))
            if rng.random() < q + (1 - q) * neg:
                E = new
            bad += not any(target in V and dep <= d and w >= (lam / (D + 1)) ** d * (1 - 1e-9) for V, w, dep in E)
            rounds += 1
            if len(E) > 300:
                break
    return rounds, bad, worst


r_, bad, worst = play_algorithm()
report(bad == 0, "Algorithm on random graphs, %d rounds: error and update probabilities, weight identity, "
       "surviving expert, violations: %d" % (r_, bad))
report(worst <= 20, "Algorithm on random graphs, max of error*q*L/gain: %.4f (need <= 20)" % worst)

# ---------- Lower bound: exact checks of the construction ----------
for r, k in ((2, 2), (2, 3), (3, 2), (3, 3), (5, 2), (7, 2)):
    P = list(itertools.product(range(r), repeat=k))
    n = len(P)
    H = [frozenset(i for i, p in enumerate(P) if (sum(a * c for a, c in zip(u, p)) + w) % r == 0)
         for u in P for w in range(r)]
    S = range(r * n)
    bad = len(H) != r * n
    N = {("p", i): {("p", i), "R"} for i in range(n)}
    N["R"] = {"R", "z"} | {("p", i) for i in range(n)}
    N["z"] = {"z", "R"}
    N["L"] = {"L"}
    for s in S:
        N["v", s] = {("v", s), "L"} | {("p", i) for i in range(n) if i not in H[s]}
        N["L"].add(("v", s))
        for i in range(n):
            if i not in H[s]:
                N["p", i].add(("v", s))
    bad += any(x not in N[y] for x in N for y in N[x])
    bad += max(len(c) - 1 for c in N.values()) != r * n if r > 2 else 0
    for j in range(n):
        In = [s for s in S if j in H[s]]
        bad += len(In) != n                                             # n members of the pool contain j
        bad += any(("p", j) in N[x] for x in ["L", "z"] + [("v", s) for s in In]) or ("p", j) not in N["R"]
        for a in range(n):
            if a != j:
                bad += Fr(sum(a in H[s] for s in In), len(In)) != Fr(1, r)     # pairwise independence
        # likelihood ratios: reveal of s: (1/n)/(1/(rn)) = r; no reveal: 1 for a != j, 0 for a = j
        bad += Fr(1, len(In)) / Fr(1, r * n) != r
    bad += any(sum(a in H[s] for s in S) * r != len(S) for a in range(n))
    rng = random.Random(0)
    for _ in range(3000):                                               # the signal determines the response
        F = rng.sample(range(n), rng.randint(1, min(n, 5)))
        s = rng.randrange(r * n)
        a = min(F)
        reach = [i for i in F if ("p", i) in N["v", s]]
        if a not in H[s]:
            bad += min(reach) != a
        bad += bool(reach) != any(i not in H[s] for i in F)
    report(bad == 0, "Hyperplane graph (r,k)=(%d,%d), n=%d: degrees, realizability, independence, ratios, "
           "responses, violations: %d" % (r, k, n, bad))

# Littlestone dimension of d copies of the singleton class
for m, d in ((3, 1), (3, 2), (2, 3)):
    one = [tuple(int(i == j) for i in range(m)) for j in range(m)]
    V = frozenset(sum(c, ()) for c in itertools.product(one, repeat=d))
    report(ldim(V) == d, "%d copies of the singletons on %d points: Littlestone dimension %d" % (d, m, ldim(V)))


# ---------- Lower bound for small T (Proposition 4): exact, all prediction rules ----------
for m, d in ((1, 1), (2, 1), (3, 1), (1, 2), (1, 3)):
    k = 2 ** m
    cols = [(i, v) for i in range(m) for v in range(-1, k)]             # v = -1 is the centre of star i
    one = [tuple(int(v == j and j >> i & 1) for i, v in cols) for j in range(k)]
    V = frozenset(sum(c, ()) for c in itertools.product(one, repeat=d))
    bad = ldim(V) != d
    sequences = []
    for js in itertools.product(range(k), repeat=d):
        y = []
        for j in js:
            for i in range(m):
                y.append(j >> i & 1)
                star = [one[j][c] for c, (s, _) in enumerate(cols) if s == i]
                bad += any(star) != y[-1]                               # realizable by the hidden hypothesis
        sequences.append(tuple(y))
    bad += sorted(sequences) != sorted(itertools.product((0, 1), repeat=m * d))   # independent fair bits
    # the prediction at a centre depends on the earlier labels only; try every such rule
    past = [h for t in range(m * d) for h in itertools.product((0, 1), repeat=t)]
    rules = 0
    for values in itertools.product((0, 1), repeat=len(past)):
        rule = dict(zip(past, values))
        total = sum(rule[y[:t]] != y[t] for y in sequences for t in range(m * d))
        bad += Fr(total, len(sequences)) != Fr(m * d, 2)
        rules += 1
    report(bad == 0, "Proposition 4, Delta=%d, d=%d: dimension, realizability, mean mistakes = %s for all %d rules, "
           "violations: %d" % (k, d, Fr(m * d, 2), rules, bad))


# ---------- Lower bound: choice of parameters in Theorem 2 ----------
def is_prime(v):
    if v < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if v % p == 0:
            return v == p
    d, s = v - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, v)
        if x in (1, v - 1):
            continue
        for _ in range(s - 1):
            x = x * x % v
            if x == v - 1:
                break
        else:
            return False
    return True


bad = cases = 0
low = 9e9
for i in range(60):
    lnn = 30 * 1.25 ** i
    lx = ln(1e6)
    while lx + ln(lnn) <= min(lnn / 2, 60):                             # T = x ln n <= sqrt(n)
        x = math.exp(lx)
        T = x * lnn
        rho = math.sqrt(x * lx)
        r = math.ceil(rho)
        while not is_prime(r):
            r += 1
        k = int(lnn / ln(r))
        K = math.floor(r * k / 160)
        size = math.sqrt(T * lnn / lx)
        hit = k / 160 * math.exp((1 - 0.75 * k) * ln(r))
        bad += not (7 <= r <= 2 * rho and k >= 2 and ln(r) <= lx and T >= 2 * K and hit <= 0.01)
        low = min(low, (0.8 * min((T - K) / r, 0.48 * K) - 1) / size)
        cases += 1
        lx += 0.7
report(bad == 0, "Theorem 2, conditions on r, k, K in %d cases, violations: %d" % (cases, bad))
report(low >= 0.001, "Theorem 2, min of lower bound/sqrt(T ln n/ln(T/ln n)): %.5f (need >= 0.001)" % low)


# ---------- Lower bound: one natural learner against the hyperplane rounds ----------
def errors_to_hit(r, k, rng):
    """the learner explores with probability 1/r and otherwise plays a random surviving singleton"""
    P = list(itertools.product(range(r), repeat=k))
    j = rng.choice(P)
    V = P[:]
    err = 0
    while True:
        u = [rng.randrange(r) for _ in range(k)]
        w = -sum(a * c for a, c in zip(u, j)) % r
        inside = lambda p: (sum(a * c for a, c in zip(u, p)) + w) % r == 0
        if rng.random() < 1 / r:
            V = [p for p in V if inside(p)]
            continue
        a = rng.choice(V)
        if a == j:
            return err
        if inside(a):
            V = [p for p in V if inside(p)]
        else:
            err += 1
            V.remove(a)


rng = random.Random(2)
for r, k in ((5, 3), (11, 3), (23, 3), (41, 2)):
    m = sum(errors_to_hit(r, k, rng) for _ in range(40)) / 40
    report(m >= r * k / 160, "Hyperplane rounds (r,k)=(%d,%d): mean errors before the hidden point is played %.2f = "
           "%.3f rk (need >= rk/160)" % (r, k, m, m / (r * k)))
print("all checks passed" if not failed else "%d checks failed" % failed)
raise SystemExit(failed > 0)
