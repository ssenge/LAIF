"""Brute-force check of the weighted edit anchor lemma with free local boundaries.

Setting: normalized integer weights (w(a,a) = 0, every other operation costs >= 1).
For a position x of X, let i be the least position with |LZ(X(i..x])| <= c*k + 2 and
j the largest with |LZ(X(x..j])| <= c*k + 2.  The local problem aligns X(i..j] with a
fragment Y(ys..ye] whose start lies within k of i and whose end lies within k of
j + |Y| - |X| (fixed at 0 or |Y| when i = 0 or j = |X|).  Claim: if ed_w(X,Y) <= k,
then for every optimal local alignment and every (x, y) on it, (x, y) lies on an
optimal global alignment.
"""
import random, sys

def lz77(s):
    n, p, z = len(s), 0, 0
    while p < n:
        best = 0
        for q in range(p):
            l = 0
            while p + l < n and s[q + l] == s[p + l]:
                l += 1
            best = max(best, l)
        p += max(1, best); z += 1
    return z

def dp(X, Y, w, starts=None):
    """Forward DP; starts: dict y -> initial cost at row 0 (None = only (0,0))."""
    INF = float("inf"); n, m = len(X), len(Y)
    D = [[INF] * (m + 1) for _ in range(n + 1)]
    if starts is None: starts = {0: 0}
    for y, c in starts.items(): D[0][y] = c
    for a in range(n + 1):
        for b in range(m + 1):
            v = D[a][b]
            if a and D[a-1][b] + w[(X[a-1], '')] < v: v = D[a-1][b] + w[(X[a-1], '')]
            if b and D[a][b-1] + w[('', Y[b-1])] < v: v = D[a][b-1] + w[('', Y[b-1])]
            if a and b:
                t = D[a-1][b-1] + (0 if X[a-1] == Y[b-1] else w[(X[a-1], Y[b-1])])
                if t < v: v = t
            D[a][b] = v
    return D

def rnd_path(D, X, Y, w, end, rng):
    """Random optimal path ending at (len(X), end), traced back to row 0."""
    a, b, P = len(X), end, [(len(X), end)]
    while a > 0 or (a == 0 and D[0][b] != 0 and b > 0):
        opts = []
        if a and D[a-1][b] + w[(X[a-1], '')] == D[a][b]: opts.append((a-1, b))
        if b and D[a][b-1] + w[('', Y[b-1])] == D[a][b]: opts.append((a, b-1))
        if a and b and D[a-1][b-1] + (0 if X[a-1] == Y[b-1] else w[(X[a-1], Y[b-1])]) == D[a][b]:
            opts.append((a-1, b-1))
        if a == 0 and D[0][b] == 0: break
        if not opts: break
        a, b = rng.choice(opts); P.append((a, b))
    return P[::-1]

def gen(rng, n, sigma, mut):
    s = [rng.choice(sigma) for _ in range(6)]
    while len(s) < n:
        q = rng.randrange(len(s)); l = rng.randint(4, 30)
        s += s[q:q+l]
        if rng.random() < mut: s.append(rng.choice(sigma))
    return "".join(s[:n])

def edit(rng, X, sigma, e):
    s = list(X)
    for _ in range(e):
        p = rng.randrange(len(s) + 1); op = rng.randrange(3)
        if op == 0 and p < len(s): s[p] = rng.choice(sigma)
        elif op == 1 and p < len(s): del s[p]
        else: s.insert(p, rng.choice(sigma))
    return "".join(s)

def trial(rng, c, sigma="abc", W=4, n=160, padded=False, emax=3):
    w = {}
    for a in sigma:
        w[(a, '')] = rng.randint(1, W); w[('', a)] = rng.randint(1, W)
        for b in sigma:
            if a != b: w[(a, b)] = rng.randint(1, W)
    X = gen(rng, n, sigma, 0.3); Y = edit(rng, X, sigma, rng.randint(1, emax))
    F = dp(X, Y, w); B = dp(X[::-1], Y[::-1], {(k[0], k[1]): v for k, v in w.items()})
    d = F[len(X)][len(Y)]
    if d == 0: return None
    k = d + rng.randint(0, 2)
    x = rng.randint(0, len(X))
    T = c * k + 2
    i = x
    while i > 0 and lz77(X[i-1:x]) <= T: i -= 1
    j = x
    while j < len(X) and lz77(X[x:j+1]) <= T: j += 1
    sh = len(Y) - len(X)
    lo, hi = (0, 0) if i == 0 else (max(0, i - k), min(len(Y), i + k))
    elo, ehi = (len(Y), len(Y)) if j == len(X) else (max(0, j + sh - k), min(len(Y), j + sh + k))
    if padded:
        # fixed-end instance: #^(hi-lo) X(i..j] #^(ehi-elo) against Y(lo..ehi], with
        # w(#,c) = w(#,'') = 1; the pads absorb the free boundaries at constant cost
        pl, pr = hi - lo, ehi - elo
        Xl, Yl = "#" * pl + X[i:j] + "#" * pr, Y[lo:ehi]
        wp = dict(w); wp[('#', '')] = 1; wp[('', '#')] = 1
        for a in sigma: wp[('#', a)] = 1; wp[(a, '#')] = 1
        L = dp(Xl, Yl, wp)
        assert L[len(Xl)][len(Yl)] <= k + pl + pr
        P = rnd_path(L, Xl, Yl, wp, len(Yl), rng)
        y = rng.choice([b + lo for a, b in P if a == x - i + pl])
        # converse (IsAnchor): every global anchor (x, yg) passes the padded split test
        R = dp(Xl[::-1], Yl[::-1], wp)
        tot = L[len(Xl)][len(Yl)]; xa = x - i + pl
        for yg in range(lo, ehi + 1):
            if F[x][yg] + B[len(X) - x][len(Y) - yg] == d:
                assert L[xa][yg - lo] + R[len(Xl) - xa][len(Yl) - yg + lo] == tot, "converse"
    else:
        # local DP over X(i..j] against Y(lo..ehi], start anywhere in [lo, hi]
        Xl, Yl = X[i:j], Y[lo:ehi]
        L = dp(Xl, Yl, w, {y - lo: 0 for y in range(lo, hi + 1)})
        ends = [(L[len(Xl)][y - lo], y) for y in range(max(elo, lo), ehi + 1)]
        best = min(ends)[0]
        assert best <= k, (best, k)      # restriction of a global optimum is feasible
        end = rng.choice([y for v, y in ends if v == best])
        P = rnd_path(L, Xl, Yl, w, end - lo, rng)
        y = rng.choice([b + lo for a, b in P if a + i == x])
    glob = F[x][y] + B[len(X) - x][len(Y) - y]
    return glob == d, (i, j, len(X), k, d)

if __name__ == "__main__":
    c = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    padded = len(sys.argv) > 3 and sys.argv[3] == "pad"
    long = len(sys.argv) > 4 and sys.argv[4] == "long"   # long strings, small distances: many nontrivial windows
    kw = dict(W=2, n=360, emax=1) if long else {}
    rng = random.Random(12345 + c)
    ok = bad = nontriv = 0
    for t in range(N):
        r = trial(rng, c, padded=padded, **kw)
        if r is None: continue
        good, (i, j, n, k, d) = r
        if i > 0 or j < n: nontriv += 1
        if good: ok += 1
        else: bad += 1; print("FAIL", c, (i, j, n, k, d))
    print(f"padded={padded} long={long} c={c}: ok={ok} bad={bad} nontrivial windows={nontriv}")
    if c >= 6: assert bad == 0

def fixed_window_counterexample(seed=7, n=220, W=50):
    """X = c Z, Y = Z d with cheap indels only for c, d, under a METRIC weight function on
    {a,b,c,d,''}: the fixed local window Y(i..j+|Y|-|X|] of the unweighted lemma gives an
    anchor that lies on no optimal alignment."""
    rng = random.Random(seed)
    Z = "".join(rng.choice("ab") for _ in range(n))
    X, Y = "c" + Z, Z + "d"
    sig = "abcd"; w = {}
    gap = {'a': W, 'b': W, 'c': 1, 'd': 1}
    for a in sig:
        w[(a, '')] = w[('', a)] = gap[a]
        for b in sig:
            if a != b: w[(a, b)] = 1 if {a, b} in ({'a', 'b'}, {'c', 'd'}) else W - 1
    pts = list(sig) + ['']
    cost = lambda a, b: 0 if a == b else w[(a, b)]
    assert all(cost(a, b) <= cost(a, m) + cost(m, b) for a in pts for b in pts for m in pts)  # metric
    F = dp(X, Y, w); d = F[len(X)][len(Y)]
    B = dp(X[::-1], Y[::-1], w)
    k = d; T = 6 * k + 2; x = len(X) // 2
    i = x
    while i > 0 and lz77(X[i-1:x]) <= T: i -= 1
    j = x
    while j < len(X) and lz77(X[x:j+1]) <= T: j += 1
    assert 0 < i and j < len(X)
    Xl, Yl = X[i:j], Y[i:j]                       # fixed ends, as in the unweighted case
    L = dp(Xl, Yl, w)
    bad = []
    for y in range(len(Yl) + 1):
        if L[x - i][y] + dp(Xl[x-i:][::-1], Yl[y:][::-1], w)[len(Xl) - x + i][len(Yl) - y] == L[len(Xl)][len(Yl)]:
            if F[x][y + i] + B[len(X) - x][len(Y) - y - i] != d: bad.append(y + i)
    return d, L[len(Xl)][len(Yl)], bad

if __name__ == "__main__":
    d, loc, bad = fixed_window_counterexample()
    print(f"fixed window: global {d}, local {loc}, wrong anchors {bad[:5]}")
    assert d == 2 and loc > d and bad
    print("all checks passed")
