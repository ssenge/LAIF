"""Exact test of the flow network for the mixture rule: for random D (integers over N), random weights and every level v,
the maximum flow equals min over cuts U with i in U, U subset of S_v = {x : D(j,x) >= v}, of sum_k omega_k r_k(U)."""
import itertools, random, sys, time
from collections import defaultdict, deque
INF = 10**15

def tournament(m, rng):
    N = rng.randint(2, 9); w = [[0]*m for _ in range(m)]
    if rng.random() < .5:                                        # N random rankings
        for _ in range(N):
            p = list(range(m)); rng.shuffle(p)
            for a in range(m):
                for b in range(a+1, m): w[p[a]][p[b]] += 1
    else:                                                        # any matrix
        for a in range(m):
            for b in range(a+1, m): w[a][b] = rng.randint(0, N); w[b][a] = N-w[a][b]
    return [[w[b][a] for b in range(m)] for a in range(m)]       # D(a,b) = w_ba

def value(D, i, j, om, U):
    R = [y for y in range(len(D)) if y not in U]
    return sum(o*(max(max(D[k][y], D[i][y]) for y in R) if k in U else D[i][k]) for k, o in om.items())

def network(D, i, j, om, S):
    node = lambda x: 's' if x == i else (x if x in S else 't')
    cap = defaultdict(lambda: defaultdict(int))
    for k, o in om.items():
        if k != i: cap['s'][node(k)] += o*D[i][k]
        if k in S:
            c = {y: max(D[k][y], D[i][y]) for y in range(len(D)) if y != k}; last = 0
            for t in sorted({x for x in c.values() if x > 0}):
                a = ('a', k, t); cap[node(k)][a] += o*(t-last); last = t
                for y in c:
                    if c[y] >= t: cap[a][node(y)] = INF
    return cap

def maxflow(cap):
    f = 0
    while True:
        par = {'s': None}; q = deque('s')
        while q and 't' not in par:
            x = q.popleft()
            for y, c in list(cap[x].items()):
                if c > 0 and y not in par: par[y] = x; q.append(y)
        if 't' not in par: return f
        path = []; y = 't'
        while par[y] is not None: path.append((par[y], y)); y = par[y]
        b = min(cap[x][y] for x, y in path); f += b
        for x, y in path: cap[x][y] -= b; cap[y][x] += b

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); end = time.time()+float(sys.argv[2]); n = split = 0
    while time.time() < end:
        m = rng.randint(3, 8); D = tournament(m, rng); i, j = rng.sample(range(m), 2)
        om = {k: rng.choice((0, 1, 1, 2, 5)) for k in range(m) if k != j}
        for v in {D[j][u] for u in om if 0 < D[j][u] <= D[j][i]}:
            S = {x for x in om if D[j][x] >= v}; oth = sorted(S-{i})
            cuts = [frozenset({i}) | {x for x, b in zip(oth, bits) if b} for bits in itertools.product((0, 1), repeat=len(oth))]
            vals = [value(D, i, j, om, U) for U in cuts]; best = min(vals); g = maxflow(network(D, i, j, om, S))
            assert best == g, (D, i, j, om, v, best, g)
            n += 1; split += best < min(vals[0], vals[-1])
    print(f'{n} networks, all equal; in {split} the best cut is neither the smallest nor the largest one')
