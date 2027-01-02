"""Exact (Fraction) checks of proofs/PROOFS.md. Every inequality with a root is checked in squared form."""
import random
from fractions import Fraction as F
from math import ceil, log2

def grow(rng, n, H, parent=None, lazy=False):
    """Non-decreasing symmetric integer weights A_0..A_H, connected; if parent is given, A_t <= parent_t."""
    mult = rng.choice([1, 1, 1, 4])            # 1: simple graphs, 4: integer weights
    if parent is None:
        order = list(range(n)); rng.shuffle(order)
        base = [(order[i], order[rng.randrange(i)]) for i in range(1, n)]
        times = {}
        for x in range(n):
            for y in range(x):
                times[x, y] = [0 if (x, y) in base or (y, x) in base else rng.randrange(0, 2*H)]
                times[x, y] += [rng.randrange(0, 2*H) for _ in range(mult-1)]
        fam = [[[0]*n for _ in range(n)] for _ in range(H+1)]
        for (x, y), ts in times.items():
            for t in range(H+1):
                fam[t][x][y] = fam[t][y][x] = sum(a <= t for a in ts)
    else:                                      # delay extra edges, or drop them; keep a spanning tree of parent_0
        P0, tree, seen = parent[0], set(), [0]
        while len(seen) < n:
            x, y = rng.choice([(x, y) for x in seen for y in range(n) if y not in seen and P0[x][y]])
            tree |= {(x, y), (y, x)}; seen.append(y)
        start = {(x, y): 0 if (x, y) in tree else rng.randrange(0, 2*H) for x in range(n) for y in range(x)}
        fam = [[[0]*n for _ in range(n)] for _ in range(H+1)]
        for (x, y), a in start.items():
            for t in range(H+1):
                v = parent[t][x][y] if t >= a else (1 if (x, y) in tree else 0)
                fam[t][x][y] = fam[t][y][x] = v
    if lazy:
        for A in fam:
            for x in range(n): A[x][x] = sum(A[x][y] for y in range(n) if y != x)
    return fam

deg = lambda A: [sum(r) for r in A]
def energy(A, f):
    n = len(f); return sum(A[x][y]*(f[x]-f[y])**2 for x in range(n) for y in range(x))
def step(A, p):
    n = len(p); m = deg(A); return [sum(p[x]*A[x][y]/F(m[x]) for x in range(n)) for y in range(n)]
def psis(fam, b):
    n = len(fam[0]); out = [None]*(b+1) + [[F(0)]*n]
    for s in range(b, -1, -1):
        m, f = deg(fam[s]), out[s+1]
        out[s] = [(x == 0) + sum(fam[s][x][y]*f[y] for y in range(n))/F(m[x]) for x in range(n)]
    return out
def sqrt_le(a, b2):       # a <= sqrt(b2)
    return a <= 0 or a*a <= b2
def sum2(H, a2, b2):      # H <= sqrt(a2)+sqrt(b2)
    r = H*H - a2 - b2; return r <= 0 or r*r <= 4*a2*b2

def run(seed, stats):
    rng = random.Random(seed); n, T = rng.randint(2, 6), rng.randint(3, 11)
    lazy = rng.random() < .25
    Gp = grow(rng, n, T, lazy=lazy); G = grow(rng, n, T, parent=Gp)
    if lazy:
        for A in G:
            for x in range(n): A[x][x] = sum(A[x][y] for y in range(n) if y != x)
    assert all(G[t][x][y] <= Gp[t][x][y] for t in range(T+1) for x in range(n) for y in range(n))
    laws = {}
    for name, fam in (("G", G), ("H", Gp)):
        p = [[F(x == 0) for x in range(n)]]
        for t in range(T): p.append(step(fam[t], p[-1]))
        laws[name] = p
        m = [deg(A) for A in fam]; d0, D = m[0][0], m[T][0]
        W = [sum(p[r][0]/m[r][0] for r in range(t)) for t in range(T+1)]
        psi = psis(fam, T); N = [sum(p[r][0] for r in range(t)) for t in range(T+2)]
        # Lemma 1
        for t in range(1, T+1):
            assert sum(p[r][x]**2/F(m[r][x]) for r in range(t) for x in range(n)) <= 2*W[t]
            assert t*sum(p[t][x]**2/F(m[t-1][x]) for x in range(n)) <= 2*W[t]
            for phi in (psi[t], [F(rng.randint(-5, 5)) for _ in range(n)]):
                assert sqrt_le(phi[0]-sum(a*b for a, b in zip(p[t], phi)), 2*W[t]*energy(fam[t-1], phi))
        # Lemma 2, mass bound (2), Theorem 2
        for s in range(T+1):
            S = max(psi[q][0] for q in range(s, T+1))
            assert energy(fam[s], psi[s]) <= 2*sum(m[r][0]*(psi[r][0]-psi[r+1][0]) for r in range(s, T+1)) <= 2*D*S
            assert max(psi[s]) <= S
            assert sum(m[s][x]*psi[s][x] for x in range(n)) <= D*(T-s+1)
            assert psi[s][0]*d0 <= 4*D*N[T+1]
            stats["restart"] = max(stats["restart"], float(psi[s][0]/N[T+1]))
        # killed inequality (4)
        t = rng.randint(1, T); w = p[:t]; q = F(0); cur = p[t][:]
        for s in range(t, T+1):
            q += cur[0]; cur[0] = F(0)
            assert sqrt_le((1-q)*psi[s][0]-sum(a*b for a, b in zip(cur, psi[s])), 2*W[t]*energy(fam[s], psi[s]))
            if s < T: cur = step(fam[s], cur)
    # Lemma 3, Theorem 1
    p, pp = laws["G"], laws["H"]; d0, D = deg(G[0])[0], deg(Gp[T])[0]
    W = [sum(p[r][0]/F(deg(G[r])[0]) for r in range(t)) for t in range(T+2)]
    for b in range(1, T+1):
        ps = psis(Gp, b)
        for q in range(0, b+1):
            H = ps[q][0]
            if H < max(ps[j][0] for j in range(q, b+1)): continue
            for r in range(1, q+2):            # G_{r-1} inside G'_q
                assert sum2(H, 4*W[r]*D*H, 2*W[r]/r*H*D*(b-q+1))
    N, Np = sum(p[t][0] for t in range(T+1)), sum(pp[t][0] for t in range(T+1))
    k = F(D, d0)
    assert Np <= 2*N + 12*k*N*ceil(log2((T+1)/N))
    inside = lambda A, B: all(A[x][y] <= B[x][y] for x in range(n) for y in range(n))
    for a in range(T+1):                       # Theorem 6, one block
        for e in range(a, T+1):
            if (a >= 1 and e <= 2*a-1) or inside(G[e], Gp[a]):
                assert sum(pp[t][0] for t in range(a, e+1)) <= 12*k*N; stats["blocks"] += 1
    K = 1 + sum(Gp[t] != Gp[t-1] for t in range(1, T+1))
    assert Np <= 12*K*k*N
    stats["pair"] = max(stats["pair"], float(Np/N)); stats["pair/kappa"] = max(stats["pair/kappa"], float(Np/N/k))

if __name__ == "__main__":
    st = {"restart": 0., "pair": 0., "pair/kappa": 0., "blocks": 0}
    for seed in range(600): run(seed, st)
    print("all asserts passed", st)
