"""Exact checks of the structural claims in proofs/PROOFS.md (Lemmas 2-5) on random periodic graphs with range <= 4."""
import itertools, random
import numpy as np
random.seed(3)
W = 18                                     # free window; minus to its left, plus to its right (right interface)

def graph(L, E):                           # E: set of (residue, step>0); neighbours of v
    def nb(v):
        return [v+s for (r, s) in E if v % L == r] + [v-s for (r, s) in E if (v-s) % L == r]
    return nb

def connected(L, E):
    nb = graph(L, E); seen = {0}; st = [0]
    while st:
        for u in nb(st.pop()):
            if -60 <= u <= 60 and u not in seen: seen.add(u); st.append(u)
    return all(v in seen for v in range(L+1))

def canon(m, L):                           # m = frozenset of minus sites >= 0, all sites < 0 minus -> (shape mod L, volume)
    a = 0
    while a in m: a += 1
    k = a // L
    return frozenset(v - k*L for v in m if v >= k*L), k*L

def minimal_cuts(L, E):
    nb = graph(L, E); best = 10**9; out = []
    x = np.arange(2**W); K = 4
    spin = lambda v: np.ones(2**W, int) if v < 0 else (np.zeros(2**W, int) if v >= W else (x >> v) & 1)
    e = sum((spin(v) != spin(v+s)).astype(int) for v in range(-K, W) for (r, s) in E if v % L == r)
    c0 = e.min()
    return c0, [frozenset(v for v in range(W) if m >> v & 1) for m in np.flatnonzero(e == c0)]

def flips(m, nb):                          # tie flips of a right interface, as (new set, dV); asserts no downhill flip
    res = []
    for v in range(-5, max(m, default=-1)+6):
        mv = v < 0 or v in m
        same = sum(((u < 0 or u in m) == mv) for u in nb(v)); deg = len(nb(v))
        assert 2*same >= deg
        if 2*same == deg: res.append((v, -1 if mv else 1))
    return res

def analyse(L, E):
    nb = graph(L, E); c0, cuts = minimal_cuts(L, E)
    hull = 0; reps = {}
    for m in cuts:
        a = min(v for v in range(W+1) if v not in m); b = max(m, default=-1)
        if a < L or a >= 2*L: continue      # keep cuts away from the left end of the window
        hull = max(hull, b-a)
        reps[canon(m | frozenset(), L)[0]] = 1
    shapes = list(reps)
    idx = {s: i for i, s in enumerate(shapes)}; n = len(shapes)
    Q = np.zeros((n, n)); b = np.zeros(n); up = [0]*n; dn = [0]*n
    for s in shapes:
        i = idx[s]; big = frozenset(range(2*L)) | frozenset(v+2*L for v in s)
        for v, dv in flips(big, nb):
            t = canon(big ^ {v}, L)[0]; j = idx[t]
            Q[i, j] += .5; Q[i, i] -= .5; b[i] += dv/2
            if dv > 0: up[i] = 1
            else: dn[i] = 1
    assert np.allclose(Q, Q.T)             # symmetric rates on the finite quotient
    g = np.linalg.lstsq(Q, -b, rcond=None)[0]
    assert np.allclose(Q @ g, -b, atol=1e-8)   # Poisson equation solvable: zero mean drift on every class
    return c0, hull, n, all(up), all(dn), any(up) or any(dn), np.ptp(g)

def has_stable(L, E, w=14):                # brute force: a finite stable set inside [0, w)
    nb = graph(L, E); x = np.arange(1, 2**w); ok = np.ones(len(x), bool)
    for v in range(w):
        ins = sum(((x >> u) & 1) if 0 <= u < w else 0*x for u in nb(v))
        ok &= ((x >> v) & 1 == 0) | (2*ins > len(nb(v)))
    return ok.any()

seen = yes = no = stab = 0
fixed = [(1, {(0, 1)}), (1, {(0, 1), (0, 2)}), (1, {(0, 1), (0, 3)}), (1, {(0, 2), (0, 3)})]
while seen < 40:
    if fixed: L, E = fixed.pop(0); cay = True
    else:
        cay = False; L = random.choice([2, 3])
        allE = [(r, s) for r in range(L) for s in range(1, 5)]
        E = set(random.sample(allE, random.randint(2, 6)))
        if not connected(L, E): continue
    c0, hull, n, up, dn, _, G = analyse(L, E); seen += 1
    assert hull < W-2*L, (L, E, hull)      # hull well inside the window
    assert up == dn                        # Lemma 3: movable in one direction iff in the other
    if cay: assert up
    st = has_stable(L, E); stab += st
    assert not (up and st)                 # movable cuts: no finite stable set seen
    yes += up; no += not up
    if seen <= 12: print(L, sorted(E), "c0", c0, "hull", hull, "shapes", n, "movable", up, "osc(g) %.2f" % G)
print("graphs", seen, "movable", yes, "blocked", no, "with a stable set in a window of 14:", stab)
assert yes > 8 and no > 5

# Single killed seed on steps {1,3}: direct Glauber dynamics in a plus sea; H * P(width reaches H before D), and
# m * P(displacement reaches m) (Lemmas 4 and 5).
nb = graph(1, {(0, 1), (0, 3)})
def run(l, D, H, m):
    S = set(range(1, l+1))
    while S:
        if len(S) <= D: return 0
        if H and len(S) >= H: return 1
        lo, hi = min(S), max(S)
        if m and (hi-l >= m or 1-lo >= m): return 1
        L = []
        for v in list(range(lo-3, lo+10)) + list(range(max(lo+10, hi-9), hi+4)):
            k = sum(u in S for u in nb(v)); dis = 4-k if v in S else k
            assert dis <= 2                # far apart interfaces: only ties
            if dis == 2: L.append(v)
        S ^= {random.choice(L)}
    return 0
for H, N in ((40, 3000), (80, 1000)):
    P = sum(run(24, 14, H, 0) for _ in range(N))/N; R = sum(run(24, 14, 0, H) for _ in range(N))/N
    print("H=m=%d  H*P(width)=%.1f  m*P(displacement)=%.1f" % (H, H*P, H*R))
    assert 4 < H*P < 40 and H*R < 100
