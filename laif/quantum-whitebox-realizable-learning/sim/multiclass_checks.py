"""Checks for the multi-class reduction: Natarajan growth bound, digit-class VC dimension, plurality vote."""
import itertools, math, random

def natarajan_dim(C, X):
    best = 0
    for r in range(1, len(X) + 1):
        found = False
        for S in itertools.combinations(X, r):
            pats = {tuple(c[x] for x in S) for c in C}
            # need f1, f2 differing on every point of S with all 2^r mixtures present
            vals = [sorted({p[i] for p in pats}) for i in range(r)]
            for f1 in itertools.product(*vals):
                for f2 in itertools.product(*vals):
                    if any(a == b for a, b in zip(f1, f2)):
                        continue
                    if all(tuple(f1[i] if T >> i & 1 else f2[i] for i in range(r)) in pats for T in range(2 ** r)):
                        found = True; break
                if found: break
            if found: break
        if not found:
            return best
        best = r
    return best

def vc_dim(B, X):
    best = 0
    for r in range(1, len(X) + 1):
        if any(len({tuple(b[x] for x in S) for b in B}) == 2 ** r for S in itertools.combinations(X, r)):
            best = r
        else:
            return best
    return best

def growth_bound(m, d, k):
    return sum(math.comb(m, i) * math.comb(k, 2) ** i for i in range(d + 1))

def main(trials=300, seed=1):
    rng = random.Random(seed)
    for _ in range(trials):
        n, k = rng.randint(2, 4), rng.randint(2, 5)
        X = list(range(n))
        C = [tuple(rng.randrange(k) for _ in X) for _ in range(rng.randint(1, 12))]
        C = list(set(C))
        dN = natarajan_dim(C, X)
        # Natarajan-type growth bound (Ben-David et al.) on every subset
        for r in range(1, n + 1):
            for S in itertools.combinations(X, r):
                assert len({tuple(c[x] for x in S) for c in C}) <= growth_bound(r, dN, k)
        L = max(1, math.ceil(math.log2(k)))
        for j in range(L):
            B = [tuple((c[x] >> j) & 1 for x in X) for c in C]
            assert vc_dim(B, X) <= max(1, dN) * (4 * math.log2(k) + 6)
        # multi-class error region is the union of digit error regions
        h = C[0]
        for c in C:
            wrong = {x for x in X if h[x] != c[x]}
            assert wrong == {x for x in X for j in range(L) if (h[x] >> j & 1) != (c[x] >> j & 1)}
    # digit classes can have larger VC dimension than the Natarajan dimension
    Cex = [(0, 2), (2, 1), (1, 0), (3, 3)]  # labels 0,2 have digit 0 equal 0; 1,3 have digit 0 equal 1
    assert natarajan_dim(Cex, [0, 1]) == 1 and vc_dim([tuple(v & 1 for v in c) for c in Cex], [0, 1]) == 2
    # plurality: a label with weight > 1/2 wins
    for _ in range(2000):
        w = [rng.random() for _ in range(6)]; lab = [rng.randrange(4) for _ in range(6)]
        tot = sum(w); wt = [sum(wi for wi, l in zip(w, lab) if l == y) for y in range(4)]
        for y in range(4):
            if wt[y] > tot / 2:
                assert all(wt[z] < wt[y] for z in range(4) if z != y)
    print("multiclass checks passed")

if __name__ == "__main__":
    main()
