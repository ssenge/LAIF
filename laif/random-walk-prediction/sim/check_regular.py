"""Checks for proofs/PROOFS.md, part B: explicit small graph, then the class-lumped chain at the theorem's parameters."""
import numpy as np, math
from collections import defaultdict

def explicit(J, k):                       # k[i] = depth of trap i (0-based)
    adj = defaultdict(set); cls = {}; cnt = [0]
    def new(c): v = cnt[0]; cnt[0] += 1; cls[v] = c; adj[v]; return v
    def e(a, b): assert a != b and b not in adj[a]; adj[a].add(b); adj[b].add(a)
    def cap(s, name):
        a, b = new((*name, 'ab')), new((*name, 'ab')); c, d = new((*name, 'cd')), new((*name, 'cd'))
        for x, y in ((s, a), (s, b), (a, c), (a, d), (b, c), (b, d), (c, d)): e(x, y)
    def leaf(p, name): s = new((*name, 's')); e(p, s); cap(s, name)
    z = [new(('z', i)) for i in range(J)]
    for i in range(J - 1): e(z[i], z[i+1])
    leaf(z[0], ('L',)); leaf(z[-1], ('R',))
    for i in range(J):
        p = z[i]
        for a in range(1, J): q = new(('p', i, a)); e(p, q); leaf(q, ('q', i, a)); p = q
        w = new(('t', i, 0)); e(p, w); lev = [w]
        for l in range(1, k[i] + 1):
            nxt = []
            for v in lev:
                for _ in 'xy': c = new(('t', i, l)); e(v, c); nxt.append(c)
            lev = nxt
        for s in lev: cap(s, ('c', i))
    return adj, cls

def lumped(J, k):
    idx, m, E = {}, [], []
    def new(c, mult=1): idx[c] = len(m); m.append(float(mult)); return idx[c]
    def cap(s, name, mult):
        a, c = new((*name, 'ab'), 2*mult), new((*name, 'cd'), 2*mult); E.extend([(s, a, 2*mult), (a, c, 4*mult)])
    def leaf(p, name): s = new((*name, 's')); E.append((p, s, 1)); cap(s, name, 1)
    z = [new(('z', i)) for i in range(J)]
    for i in range(J - 1): E.append((z[i], z[i+1], 1))
    leaf(z[0], ('L',)); leaf(z[-1], ('R',))
    for i in range(J):
        p = z[i]
        for a in range(1, J): q = new(('p', i, a)); E.append((p, q, 1)); leaf(q, ('q', i, a)); p = q
        w = new(('t', i, 0)); E.append((p, w, 1)); p = w
        for l in range(1, k[i] + 1): q = new(('t', i, l), 2**l); E.append((p, q, 2**l)); p = q
        cap(p, ('c', i), 2**k[i])
    m = np.array(m); L = np.zeros((len(m),)*2)
    for a, b, c in E: L[a, b] -= c; L[b, a] -= c; L[a, a] += c; L[b, b] += c
    return idx, m, L, np.eye(len(m)) - L/(6*m[:, None])

def power(P, t):
    R = None
    while t:
        if t & 1: R = P if R is None else R @ P
        P = P @ P; t >>= 1
    return R

def N0(J): return 6*J*J - 5*J + 10
# --- 1. explicit graph: simple, cubic, connected, sizes; lumping; upper bound; t_hit <= 6 n * diam
J, k = 3, [2, 3, 4]
adj, cls = explicit(J, k); n = len(adj)
assert all(len(s) == 3 for s in adj.values()) and n == N0(J) + sum(6*2**x - 1 for x in k)
A = np.zeros((n, n))
for v in adj:
    for x in adj[v]: A[v, x] = 1
P = np.eye(n)/2 + A/6
Z = np.linalg.inv(np.eye(n) - P + 1/n) - 1/n                 # = sum_t (P^t - 1/n)
H = math.ceil((n*(np.diag(Z)[None, :] - Z)).max())
dist = np.full((n, n), 99); R = np.eye(n)
for r in range(n):
    dist[(R > 0) & (dist == 99)] = r; R = ((R @ (A + np.eye(n))) > 0).astype(float)
    if dist.max() < 99: break
assert H <= 6*n*dist.max()
idx, m, L, Q = lumped(J, k)
assert m.sum() == n
cl = np.array([idx[cls[v]] for v in range(n)])
Pt, Qt, S = np.eye(n), np.eye(len(m)), np.zeros(n)
for t in range(H + 1):
    S += Pt.max(1)
    if t % 500 == 0:
        assert np.allclose(np.bincount(cl, Pt[0], len(m)), Qt[0], atol=1e-10)
    Pt, Qt = Pt @ P, Qt @ Q
ratio = (S/((H + 1)/n)).max()
assert ratio <= 1 + math.sqrt(2 + math.log(n))
print(f"explicit n={n} H={H} sup over all sequences={ratio:.3f} <= {1+math.sqrt(2+math.log(n)):.3f}")

# --- 2. theorem parameters k_i = J+4i, i=1..J
for J in (7, 8):
    k = [J + 4*i for i in range(1, J+1)]; idx, m, L, P = lumped(J, k); n = m.sum()
    V = [6*2**x for x in k]; z = [idx['z', i] for i in range(J)]; w = [idx['t', i, 0] for i in range(J)]
    u = z[0]; total = 0
    assert n == N0(J) + sum(v - 1 for v in V) and n <= 1.125*V[-1]
    for j in range(J):
        D = np.setdiff1d(np.arange(len(m)), [x for i in range(j, J) for x in range(idx['t', i, 0], idx['c', i, 'cd']+1)])
        assert m[D].sum() <= V[j]/8
        LD = L[np.ix_(D, D)]; pos = list(D).index(u)
        h = np.linalg.solve(LD, -L[D, w[j]])
        ET = np.linalg.solve(LD, 6*m[D]); ETh = np.linalg.solve(LD, 6*m[D]*h)
        assert J*h[pos] >= math.sqrt(J)/2 and ET[pos] <= 1.5*J*V[j]
        assert ETh[pos] <= 2*J*V[j]*h[pos]                     # E_u[T_A ; w_j first]
        B = np.arange(idx['t', j, 1], idx['c', j, 'cd']+1)     # trap without w_j
        b = V[j] - 1
        Zw = (m[B] @ np.linalg.solve(L[np.ix_(B, B)], 6*m[B]))/b**2
        assert Zw < 7
        K = P.copy(); K[z[j]] = 0; K[z[j], z[j]] = 1            # absorbed at z_j
        assert power(K, 2*J*b)[w[j], z[j]] <= 0.5
        t0, t1 = 3*J*V[j], 7*J*V[j]//2
        M0, M1 = power(P, t0), power(P, t1)
        assert M1[w[j], w[j]] >= 1/(8*V[j])
        assert min(M0[u, w[j]], M1[u, w[j]]) >= h[pos]/(24*V[j])
        total += J*V[j]/2*min(M0[u, w[j]], M1[u, w[j]])        # estimate of the window sum from its ends
    print(f"J={J} n={n:.3e} window estimate {total:.2f} >= {J**1.5/96:.3f}, last h={h[pos]:.3f}, Z_w={Zw:.2f}")

# --- 3. harmonic measure scaling (chain of unit links, arms of resistance J)
for J in (16, 64, 256, 1024):
    C, s = 0.0, 0.0
    for j in range(J, 0, -1): s += 1/(1/J + C); C = 1/(1 + 1/(1/J + C))
    print(f"J={J}: sum_j J h_j / J^1.5 = {s/J**1.5:.3f}"); assert s >= J**1.5/2
print("all checks passed")
