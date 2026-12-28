# Longest-path fixed point with integer weights; edges[u] = list of (v, weight, tag). Returns (potential or None if a positive cycle exists,
# True if a cycle of weight 0 with positive tag sum exists).
from collections import deque

def solve(edges, bound):
    n = len(edges); rev = [[] for _ in range(n)]
    for u, es in enumerate(edges):
        for v, w, _ in es: rev[v].append((u, w))
    pot = [0] * n; q = deque(range(n)); inq = [True] * n
    while q:
        v = q.popleft(); inq[v] = False
        for u, w in rev[v]:
            if w + pot[v] > pot[u]:
                pot[u] = w + pot[v]
                if pot[u] > bound: return None, None
                if not inq[u]: inq[u] = True; q.append(u)
    # tight edges carry every cycle of weight 0; strongly connected components by Kosaraju without recursion
    tight = [[(v, g) for v, w, g in es if pot[u] == w + pot[v]] for u, es in enumerate(edges)]
    order, seen = [], [False] * n
    for r in range(n):
        if seen[r]: continue
        seen[r] = True; st = [(r, 0)]
        while st:
            u, i = st.pop()
            if i < len(tight[u]):
                st.append((u, i + 1)); v = tight[u][i][0]
                if not seen[v]: seen[v] = True; st.append((v, 0))
            else: order.append(u)
    back = [[] for _ in range(n)]
    for u in range(n):
        for v, _ in tight[u]: back[v].append(u)
    comp = [-1] * n
    for r in reversed(order):
        if comp[r] >= 0: continue
        comp[r] = r; st = [r]
        while st:
            u = st.pop()
            for v in back[u]:
                if comp[v] < 0: comp[v] = r; st.append(v)
    return pot, any(comp[u] == comp[v] and g > 0 for u in range(n) for v, g in tight[u])

assert solve([[(1, 1, 1)], [(0, -1, 0)]], 100) == ([1, 0], True)
assert solve([[(1, 1, 1)], [(0, 0, 0)]], 100) == (None, None)
