"""Exact integer checks for PROOF.md, Section 10 (every arrival sequence, every time). Usage: python check_paths.py [instances] [seed]
1. All schedules allowed by (A+) and (B) on random small instances: each is a list policy whose jumps satisfy (J); each single jump never
   increases the number of jobs at any time; so no schedule ever has more jobs than PSJF.
2. Random list policies with arbitrary jumps allowed by (J), longer instances.
3. The three-job example with equal sizes that shows that (A) alone is not enough.  4. The family with unbounded ratio."""
import random, sys

def list_run(jobs, jumps):
    """jobs = [(arrival, size, rank)], rank = place in the order 'before'. jumps = {time: job}. Returns N(0), N(1), ... until empty."""
    q = [s for _, s, _ in jobs]; L = []; N = []; t = 0; i = 0; n = len(jobs); order = sorted(range(n), key=lambda j: jobs[j][0])
    while i < n or L:
        while i < n and jobs[order[i]][0] <= t:
            a = order[i]; i += 1; p = 0
            for k, j in enumerate(L):
                if jobs[j][2] < jobs[a][2]: p = k + 1
            L.insert(p, a)
        if t in jumps:
            c = jumps[t]; k = L.index(c)
            assert all(jobs[d][2] < jobs[c][2] and q[d] >= q[c] for d in L[:k]), "condition (J)"
            L.insert(0, L.pop(k))
        N.append(len(L))
        if L:
            q[L[0]] -= 1
            if q[L[0]] == 0: L.pop(0)
        t += 1
    return N

def schedules(jobs, plus=True, limit=3000):
    """All schedules (tuples of served jobs per unit slot) allowed by (A) or (A+), and (B)."""
    n = len(jobs); out = []
    def rec(t, q, last, sched):
        if len(out) >= limit: return
        J = [j for j in range(n) if jobs[j][0] <= t and q[j] > 0]
        if not J:
            if all(x == 0 for x in q): out.append(tuple(sched)); return
            rec(t + 1, q, last, sched + [None]); return
        for b in J:
            ok = all(jobs[j][1] >= q[b] for j in J if j != b)
            if plus and last[b] is None: ok = ok and all(last[j] is not None or jobs[b][2] < jobs[j][2] for j in J if j != b)
            ok = ok and all(jobs[b][0] >= last[c] and jobs[b][2] < jobs[c][2] for c in J if c != b and last[c] is not None)
            if ok:
                q2 = list(q); q2[b] -= 1; l2 = list(last); l2[b] = t + 1; rec(t + 1, q2, l2, sched + [b])
    rec(0, [s for _, s, _ in jobs], [None] * n, [])
    return out

def to_jumps(jobs, sched):
    """Times at which the served job is not at the front of the list."""
    q = [s for _, s, _ in jobs]; L = []; jumps = {}; order = sorted(range(len(jobs)), key=lambda j: jobs[j][0]); i = 0
    for t, b in enumerate(sched):
        while i < len(order) and jobs[order[i]][0] <= t:
            a = order[i]; i += 1; p = max([k + 1 for k, j in enumerate(L) if jobs[j][2] < jobs[a][2]], default=0); L.insert(p, a)
        if b is None: continue
        if L[0] != b: jumps[t] = b; L.remove(b); L.insert(0, b)
        q[b] -= 1
        if q[b] == 0: L.pop(0)
    return jumps

def N_of(jobs, sched):
    q = [s for _, s, _ in jobs]; N = []
    for t, b in enumerate(sched):
        N.append(sum(1 for j, x in enumerate(q) if x > 0 and jobs[j][0] <= t))
        if b is not None: q[b] -= 1
    return N + [0]

def instance(g, n, distinct):
    lo = g.choice([1, 3, 6]); hi = lo + g.choice([3, 6, 12]); hi = max(hi, lo + n) if distinct else hi
    sizes = g.sample(range(lo, hi + 1), n) if distinct else [g.randint(lo, hi) for _ in range(n)]
    span = max(1, int(sum(sizes) * g.choice([.3, .6, .9]))); arr = sorted(g.randint(0, span) for _ in range(n)); arr[0] = 0
    lab = [g.random() for _ in range(n)]; rk = {j: r for r, j in enumerate(sorted(range(n), key=lambda j: (sizes[j], lab[j])))}
    return [(arr[j], sizes[j], rk[j]) for j in range(n)]

if __name__ == "__main__":
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 2000; g = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    tot = chain = nontriv = 0; most = 0
    for it in range(m):
        jobs = instance(g, g.randint(3, 8), it % 2 == 0); S = schedules(jobs); base = list_run(jobs, {}); nontriv += len(S) > 1
        for s in S:
            J = to_jumps(jobs, s); ts = sorted(J); prev = base; tot += 1; most = max(most, len(ts))
            for k in range(1, len(ts) + 1):
                cur = list_run(jobs, {t: J[t] for t in ts[:k]}); chain += 1
                assert len(cur) == len(prev) and all(x <= y for x, y in zip(cur, prev)), (jobs, ts[:k]); prev = cur
            assert (prev + [0])[:len(s) + 1] == N_of(jobs, s), (jobs, s)
    print(f"1. {m} instances ({nontriv} with a choice), {tot} schedules, {chain} single jumps (at most {most} in one schedule): never more jobs")
    cnt = 0
    for it in range(4 * m):
        jobs = instance(g, g.randint(4, 14), it % 2 == 0); base = list_run(jobs, {}); J = {}; prev = base
        for t in range(len(base)):                         # try a random legal jump at each time, keep it with probability 1/2
            if g.random() < .5: continue
            for c in g.sample(range(len(jobs)), len(jobs)):
                try: cur = list_run(jobs, {**J, t: c})
                except (AssertionError, ValueError): continue
                if cur is not None:
                    J[t] = c; cnt += 1; assert all(x <= y for x, y in zip(cur, prev)), (jobs, J); prev = cur; break
    print(f"2. {4*m} random list policies, {cnt} legal jumps: never more jobs")
    jobs = [(0, 6, 2), (4, 4, 0), (5, 4, 1)]              # sizes 6, 4, 4; the second and third are tied
    P = tuple([0] * 5 + [2] * 4 + [0] + [1] * 4); assert P in schedules(jobs, plus=False) and P not in schedules(jobs, plus=True)
    A, B = N_of(jobs, P), list_run(jobs, {}); assert A[8] == 3 and B[8] == 2
    print("3. tie example: jobs in the system at time 8:", A[8], "against", B[8], "under PSJF")
    for n in (3, 6, 12):                                   # sizes scaled by u; job j+1 comes when job j has one unit left under PSJF
        u = 3 * n * n; sz = [u + n - j for j in range(n)]; ar = [0]
        for j in range(n - 1): ar.append(ar[-1] + sz[j] - 1)
        end = ar[-1] + sz[-1] - 1; D = 40 * u * n
        jobs = [(a, s) for a, s in zip(ar, sz)] + [(end + k, 1) for k in range(D)]
        def flow(srpt):
            import heapq
            h = []; i = 0; t = 0; tot = 0
            while i < len(jobs) or h:
                while i < len(jobs) and jobs[i][0] <= t: heapq.heappush(h, [jobs[i][1], i, jobs[i][1]]); i += 1
                tot += len(h); x = h[0]; x[2] -= 1
                if srpt: x[0] = x[2]
                if x[2] == 0: heapq.heappop(h)
                t += 1
            return tot
        a, b = flow(False), flow(True); assert a >= n / 2 * b * .9; print(f"4. n={n}: total response time PSJF/SRPT = {a/b:.3f}")
    print("all checks passed")
