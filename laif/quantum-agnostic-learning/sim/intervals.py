# Theorem 1 with idealized estimates: every dyadic block mass mu(B) = D(B,1) - D(B,0) is returned with an error of
# size eps_b (random sign, worst case magnitude). Domain: a fine grid of G points (a stand-in for a continuous X) with
# random weights and heavy atoms, random label probabilities. Asserts: every open gap cell has mass <= eps/(4s) in all
# but a small fraction of runs (the delta event), and the output union of <= s intervals has excess risk <= eps.
import math, numpy as np
rng = np.random.default_rng(11)

def best_union(F, s):
    """max over <= s disjoint intervals [a, b) of sum F[b] - F[a], indices 0..len(F)-1; returns value, intervals."""
    n = len(F); NEG = -1e18
    # state: j intervals closed (out) / j-th interval open (in) ; track argmax by back-pointers
    out = [[NEG] * (s + 1) for _ in range(n)]; inn = [[NEG] * (s + 1) for _ in range(n)]
    po = [[None] * (s + 1) for _ in range(n)]; pi = [[None] * (s + 1) for _ in range(n)]
    out[0][0] = 0.0
    if s >= 1: inn[0][1] = -F[0]; pi[0][1] = ('start',)
    for i in range(1, n):
        for j in range(s + 1):
            c = [(out[i-1][j], ('o', j)), (inn[i-1][j] + F[i] if j >= 1 else NEG, ('i', j))]
            out[i][j], po[i][j] = max(c, key=lambda t: t[0])
            if j >= 1:
                c = [(inn[i-1][j], ('i', j)), (out[i][j-1] - F[i], ('o0', j - 1))]
                inn[i][j], pi[i][j] = max(c, key=lambda t: t[0])
    j = max(range(s + 1), key=lambda j: out[n-1][j]); val = out[n-1][j]
    ivs = []; i = n - 1; state = 'o'; b = None
    while i >= 0:
        if state == 'o':
            p = po[i][j] if i > 0 else None
            if p is None: break
            if p[0] == 'i': b = i; state = 'i'
            i -= 1
        else:
            p = pi[i][j]
            if p[0] == 'start': ivs.append((i, b)); break
            if p[0] == 'o0': ivs.append((i, b)); j = p[1]; state = 'o'      # interval [i, b) opened at i
            else: i -= 1
    return val, ivs

def run(s, eps, delta, G):
    w = rng.dirichlet(np.full(G, 0.3)); atoms = rng.choice(G, 3, replace=False); w[atoms] += rng.uniform(0, 0.3, 3); w /= w.sum()
    k = int(rng.integers(1, 3 * s + 3)); cuts = np.sort(rng.choice(G, k, replace=False))
    eta = np.zeros(G); lo = 0
    for c in list(cuts) + [G]:
        eta[lo:c] = rng.uniform(0.3, 0.7) if rng.random() < 0.5 else rng.uniform(0, 1); lo = c
    mu_pt = w * (2 * eta - 1)                                     # D(x,1) - D(x,0)
    Ffine = np.concatenate([[0.0], np.cumsum(mu_pt)])
    opt, _ = best_union(list(Ffine), s)
    epsp = eps / (4 * s)
    M = int(math.ceil((8 / epsp) * math.log(8 / (epsp * delta))))
    z = np.unique(rng.choice(G, M, p=w))
    # cells: gap before z_1, {z_1}, gap, {z_2}, ..., gap after z_r (gaps may be empty)
    bounds = []; prev = 0
    for v in z: bounds += [(prev, v), (v, v + 1)]; prev = v + 1
    bounds.append((prev, G))
    gapmax = max(w[a:b].sum() for (a, b) in bounds[0::2])
    cellmu = np.array([mu_pt[a:b].sum() for (a, b) in bounds])
    K = int(math.ceil(math.log2(len(bounds)))); L = 2 ** K
    cellmu = np.concatenate([cellmu, np.zeros(L - len(bounds))])
    eps_b = eps / (8 * s * (K + 1))
    est = {}                                                      # (level, index) -> noisy block mass
    for lev in range(K + 1):
        size = L >> lev
        for idx in range(2 ** lev):
            est[(lev, idx)] = cellmu[idx * size:(idx + 1) * size].sum() + eps_b * rng.choice([-1.0, 1.0])
    def prefix(i):                                               # sum of cells [0, i) from <= K+1 dyadic blocks
        tot = 0.0; pos = 0
        for lev in range(K + 1):
            size = L >> lev
            if pos + size <= i: tot += est[(lev, pos // size)]; pos += size
        assert pos == i
        return tot
    Fhat = [prefix(i) for i in range(L + 1)]
    for i in range(L + 1): assert abs(Fhat[i] - cellmu[:i].sum()) <= (K + 1) * eps_b + 1e-12
    _, ivs = best_union(Fhat[:len(bounds) + 1], s)
    chosen = np.zeros(G, bool)
    for (a, b) in ivs:
        for c in range(a, b): chosen[bounds[c][0]:bounds[c][1]] = True
    nruns = int(np.sum(np.diff(np.concatenate([[0], chosen.astype(int), [0]])) == 1)); assert nruns <= s
    excess = opt - mu_pt[chosen].sum()
    return excess, gapmax <= epsp, M, K

fails = 0; worst = 0.0; n = 0
for t in range(120):
    s = int(rng.integers(1, 4)); eps = float(rng.choice([0.1, 0.05, 0.03])); delta = 0.1
    ex, netok, M, K = run(s, eps, delta, G=3000)
    n += 1
    if not netok: fails += 1; continue
    worst = max(worst, ex / eps); assert ex <= eps + 1e-12, (s, eps, ex)
assert fails <= 0.1 * n, fails
print("ok runs", n, "net failures", fails, "worst excess/eps", round(worst, 3))

# self-check of best_union against brute force on small inputs
import itertools
for _ in range(300):
    n = int(rng.integers(2, 8)); s = int(rng.integers(1, 4)); F = list(np.concatenate([[0], np.cumsum(rng.normal(size=n - 1))]))
    best = 0.0
    for k in range(1, s + 1):
        for pts in itertools.combinations(range(n), 2 * k):
            best = max(best, sum(F[pts[2*i+1]] - F[pts[2*i]] for i in range(k)))
    val, ivs = best_union(F, s)
    assert abs(val - best) < 1e-9 and len(ivs) <= s, (F, s, val, best)
    assert abs(sum(F[b] - F[a] for a, b in ivs) - val) < 1e-9 and all(a < b for a, b in ivs)
    assert all(ivs[i][1] <= ivs[i+1][0] or ivs[i+1][1] <= ivs[i][0] for i in range(len(ivs) - 1))
print("ok best_union brute force")
