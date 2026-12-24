"""Checks for README.md, Theorem 11: single vehicles on random two-way networks, roads that close and open, news that needs kappa times the driving time. Exact fractions."""
import random
from fractions import Fraction as Q
from heapq import heappush, heappop
def dist(n, adj, src, ok):
    d = {src: Q(0)}; h = [(Q(0), src)]
    while h:
        x, v = heappop(h)
        if x > d[v]: continue
        for w, a, T in adj[v]:
            if ok(a) and x + T < d.get(w, Q(10**9)): d[w] = x + T; heappush(h, (x + T, w))
    return d
def ride(n, roads, events, k, s, t, notes=True):
    """Travel time, first least time, jumps, time not up to date, bound for it. events: sorted (time, road, open?)."""
    adj = [[] for _ in range(n)]
    for a, (u, v, T) in enumerate(roads): adj[u].append((v, a, T)); adj[v].append((u, a, T))
    D = [dist(n, adj, v, lambda a: True) for v in range(n)]; ell = max(T for *_, T in roads)
    note = set()
    def state(now, p=None):  # true state, or what node p and the vehicle there know
        shut = set()
        for i, (e, a, o) in enumerate(events):
            if e + (0 if p is None else k * min(D[p][roads[a][0]], D[p][roads[a][1]])) <= now or p is not None and i in note: (shut.discard if o else shut.add)(a)
        return shut
    least = lambda p, now: dist(n, adj, t, lambda a, S=state(now): a not in S)[p]
    now, p, jumps, late, bound = Q(0), s, Q(0), Q(0), Q(0); first = least(s, now); times = [e for e, *_ in events]
    def jump(e, place, rest):  # change at time e: jump of the least time from the place (node, time still to drive to it)
        nonlocal jumps, bound
        a = next(a for x, a, _ in events if x == e); jumps += least(place, e) - dist(n, adj, t, lambda b, S=state(e - Q(1, 10**9)): b not in S)[place]
        return a
    while p != t:
        if notes: note |= {i for i, (e, a, _) in enumerate(events) if e + k * min(D[p][roads[a][0]], D[p][roads[a][1]]) <= now}
        S = state(now, p); fresh = all(i in note or e + k * min(D[p][roads[a][0]], D[p][roads[a][1]]) <= now for i, (e, a, _) in enumerate(events) if e <= now); d = dist(n, adj, t, lambda a: a not in S)
        nxt = [(T + d[w], w, a, T) for w, a, T in adj[p] if a not in S and w in d]
        if not nxt:  # waits for the next news or change
            new = min(x for e, a, _ in events for x in (e, e + k * min(D[p][roads[a][0]], D[p][roads[a][1]])) if x > now); T, q, a = new - now, p, None
        else: _, q, a, T = min(nxt)
        inside = [e for e in times if now < e <= now + T]
        for e in inside:
            z = jump(e, q, now + T - e); y = [now + T - e + min(D[q][u] for u in roads[z][:2])]
            if a is not None: y.append(e - now + min(D[p][u] for u in roads[z][:2]))
            bound += (k * min(y) / (1 - k) + ell) if k < 1 else 0
        late += T if not fresh else now + T - inside[0] if inside else 0
        now += T; p = q
    return now, first, jumps, late, bound
def randoms():
    r = random.Random(1); many = 0; tight = 0.0; worst = 0.0
    for case in range(400):
        n = r.randint(5, 9); pairs = {(i, r.randrange(i)) for i in range(1, n)}
        while len(pairs) < n + 4: u, v = r.sample(range(n), 2); pairs |= {(max(u, v), min(u, v))}
        roads = [(u, v, Q(r.randint(1, 9), r.randint(1, 3))) for u, v in sorted(pairs)]; k = Q(r.randint(1, 9), 10); shut, ev = set(), []; now = Q(0)
        for _ in range(r.randint(1, 6)):
            now += Q(r.randint(1, 40), 7); a = r.randrange(len(roads))
            if a not in shut:
                adj = [[] for _ in range(n)]
                for b, (u, v, T) in enumerate(roads): adj[u].append((v, b, T)); adj[v].append((u, b, T))
                if len(dist(n, adj, 0, lambda b: b not in shut | {a})) < n: continue
            ev.append((now, a, a in shut)); shut ^= {a}
        s, t = r.sample(range(n), 2); assert ride(n, roads, ev, k, s, t) == ride(n, roads, ev, k, s, t, False)  # part 1: notes change nothing for k < 1
        tau, first, J, U, B = ride(n, roads, ev, k, s, t)
        assert tau <= first + J + 2 * U and U <= B, (case, tau, first, J, U, B); many += U > 0
        if U: tight = max(tight, float((tau - first - J) / (2 * U))); worst = max(worst, float(U / B))
    print(f"400 random cases, 1 to 6 changes: both bounds hold; vehicle not up to date in {many}; at most {tight:.2f} of 2U and {worst:.2f} of the bound for U")
def reopened():
    """A road ahead closes and opens again while the vehicle drives towards it: not up to date until the next node that knows all."""
    roads = [(0, 1, Q(1)), (1, 2, Q(1)), (2, 3, Q(1)), (0, 4, Q(1)), (4, 5, Q(1)), (5, 6, Q(1)), (6, 3, Q(1))]
    tau, first, J, U, B = ride(7, roads, [(Q(1, 2), 2, False), (Q(101, 100), 2, True)], Q(9, 10), 0, 3); assert tau <= first + J + 2 * U and U <= B; print("closed and opened again on the way: time", tau, "| sum", first + J, "| not up to date", U)
def lines():
    for N in (1, 2, 5, 12, 30):
        for k in (Q(1, 6), Q(1, 3), Q(1), Q(5, 2)):
            way = [(i, i + 1, Q(1)) for i in range(N)]; b = N + 1; side = [0] + [N + 2 + i for i in range(N + 1)] + [b]; roads = way + [(N, b, Q(1))] + [(x, y, Q(1)) for x, y in zip(side, side[1:])]; n = 2 * N + 3; x = -(-k * N // (1 + k))
            adj = [[] for _ in range(n)]
            for a, (u, v, T) in enumerate(roads): adj[u].append((v, a, T)); adj[v].append((u, a, T))
            ev = [(Q(0), N, False)]
            tau, *_ = ride(n, roads, ev, k, 0, b); assert tau == N + 2 + 2 * x, (N, k, tau, x); assert 2 * x <= 2 * min(Q(N), k * N / (1 + k) + 1)
    for k in (Q(11, 10), Q(3)):  # part 1: z closes at time 1, N = 1
        roads = [(0, 1, Q(1)), (1, 2, Q(1)), (0, 3, Q(1)), (3, 4, Q(1)), (4, 2, Q(1))]; a, b = (ride(5, roads, [(Q(1), 1, False)], k, 0, 2, x)[0] for x in (True, False)); assert a == 5 and b >= 7, (k, a, b)
    print("network of part 4: loss 2*ceil(kN/(1+k)) in 20 cases; k = 1/6, N = 30:", 2 * -(-Q(1, 6) * 30 // (1 + Q(1, 6))), "against 60 without news")
if __name__ == "__main__": randoms(); reopened(); lines()
