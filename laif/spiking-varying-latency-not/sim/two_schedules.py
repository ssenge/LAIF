"""Builds the closure F and the two latency schedules for random networks and runs the model.
Checks: x=1: every u in F fires in round t_u; x=0: no neuron outside F fires. Integer weights, exact."""
import random, sys
from collections import defaultdict

def closure(L, n, w, b, exc, init):
    strong = [w[v][v] >= b[v] for v in range(n)]
    H = (L + 1) // 2
    t = {v: 0 for v in range(n) if init[v]}
    for v in range(n):
        if v not in t and b[v] <= 0: t[v] = 1
    kinds = defaultdict(int)
    while True:
        new = None
        T = max(t.values(), default=0)
        for u in range(n):
            if u in t: continue
            E = [v for v in t if exc[v]]
            A = [v for v in E if w[v][u] >= b[u]]
            if A: new = (u, t[random.choice(A)] + 1, 'A'); break
            ld = lambda S: sum(w[v][u] * (L if strong[v] else 1) for v in S)
            if 4 * ld(E) >= (L - 1) * b[u]:
                for j in range(T // H + 1):
                    if j * H + L <= T + 8 and ld([v for v in E if j*H <= t[v] < (j+1)*H]) >= 2 * b[u]:
                        new = (u, j * H + L, 'B1'); break
                else: new = (u, T + 8, 'B2')
                break
        if not new: return t, strong, kinds
        t[new[0]] = new[1]; kinds[new[2]] += 1

def run(L, n, w, b, exc, init, t, strong, x, wx, R):
    """neuron n is the inhibitory input x, firing in every round if x=1."""
    h = L // 2
    arr = [[0] * (n) for _ in range(R + 2 * L + 2)]
    fired = [[] for _ in range(n)]
    off = {}
    for u in range(n):                      # first fit for weak spikes to u outside F
        if u in t: continue
        bins = [0] * (h + 1)
        for v in t:
            if exc[v] and not strong[v] and w[v][u]:
                k = next(k for k in range(1, h + 1) if bins[k] + w[v][u] < b[u])
                bins[k] += w[v][u]; off[v, u] = k
    for r in range(R):
        S = [v for v in range(n) if (init[v] if r == 0 else arr[r][v] >= b[v])]
        for v in S:
            fired[v].append(r)
            for u in range(n):
                if not w[v][u]: continue
                if u == v: a = r + 1
                elif x:
                    if not exc[v]: a = r + 1 + (t.get(u, 1) - 1 - (r + 1)) % L
                    else: a = t[u] if u in t and 1 <= t[u] - r <= L else r + 1
                elif u in t or not exc[v]: a = (r // L + 1) * L
                else:
                    o = r % L
                    a = r - o + (off[v, u] if not strong[v] else (o + h + 1 if o < h else o + 1))
                assert 1 <= a - r <= L
                arr[a][u] += w[v][u]
        if x:
            for u in range(n): arr[r + 1 + (t.get(u, 1) - 1 - (r + 1)) % L][u] += wx[u]
    return fired

def net(L, n):
    exc = [random.random() < .85 for _ in range(n)]
    exc[0] = True
    b = [random.choice([L, 2*L, 4*L]) if random.random() < .97 else 0 for _ in range(n)]
    style = random.randrange(3)
    w = [[0] * n for _ in range(n)]
    for v in range(n):
        for u in range(n):
            p = random.random()
            if u == v: m = b[v] if p < .6 else (max(0, b[v] - 1) if p < .7 else 0)
            elif style == 0: m = b[u] if u == v + 1 else (random.randint(0, b[u]) if p < .1 else 0)
            elif style == 1: m = random.randint(0, max(0, 3 * b[u] // n)) if v < u else 0
            else: m = b[u] if p < 1.2 / n else (max(0, b[u] - 1) if p < .1 else (random.randint(0, 4) if p < .5 else 0))
            w[v][u] = m if exc[v] else -m * 5
    if not exc[0]: w[0][0] = 0
    return w, b, exc, [v == 0 or random.random() < .03 for v in range(n)]

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
tot = defaultdict(int)
for it in range(int(sys.argv[2]) if len(sys.argv) > 2 else 400):
    L = random.choice([64, 81, 100, 128]); n = random.randint(3, L * (L - 18) // 256)
    w, b, exc, init = net(L, n)
    t, strong, kinds = closure(L, n, w, b, exc, init)
    T = max(t.values()); assert T <= 8 * n and 32 * T <= L * (L - 18)
    f1 = run(L, n, w, b, exc, init, t, strong, 1, [-10**9] * n, T + L + 2)
    for u in t:
        assert t[u] in f1[u], ('x=1', it, L, n, u, t[u])
        if strong[u] and exc[u]: assert set(range(t[u], t[u] + L - 1)) <= set(f1[u]), ('strong', it, u)
    f0 = run(L, n, w, b, exc, init, t, strong, 0, None, 12 * L)
    for u in range(n):
        assert u in t or not f0[u], ('x=0', it, L, n, u)
    for k in kinds: tot[k] += kinds[k]
    tot['nets'] += 1; tot['outside F'] += n - len(t); tot['F'] += len(t)
print(dict(tot))
