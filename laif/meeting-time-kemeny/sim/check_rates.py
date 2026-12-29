"""Theorem. In every star whose leaves have at most three different jump rates to the centre, m(x,y) <= K for all x, y.
RATES.md reduces this to R >= 0 for the 28 polynomials R that are built here, in nonnegative variables:
 w = mass of the centre; h1, h2 = masses of the pair; P1, P2, P3 = masses of the other leaves of each class, 1+n1, 1+n2,
 1+n3 = their numbers; a1, a2, a3 = steps between the sorted times 1/Q(i,0) of the classes.
In two of the cases the variables are changed first, which splits each of them into two parts (substitutions()).
Certificate: each negative term -c x^m is covered by pairs of positive terms, with a+b = 2m,
 (k/S) c x^m <= (k/S)(c/2)(2^e x^a + 2^(-e) x^b),  sum of the k >= S,
and all right sides together use at most the positive coefficients. Only CASES, substitutions(), build(), det() and verify() are part of the proof;
the numbers a, b, e, k come from propose() in floating point and are checked by verify() in integers.
Usage: python check_rates.py [numbers of cases, 1 to 28].   Needs numpy and python-flint."""
import sys, random
from collections import Counter
from itertools import combinations, permutations, product
import numpy as np
from flint import fmpq, fmpq_mat, fmpz_mpoly_ctx, Ordering
if not __debug__: sys.exit("run without -O: the assertions are part of the proof")
NAMES = "w h1 h2 P1 P2 P3 n1 n2 n3 a1 a2 a3".split()
X = dict(zip(NAMES, fmpz_mpoly_ctx.get(NAMES, Ordering.lex).gens()))
ZERO = 0*X["w"]; ONE = ZERO+1
S, E, BITS = 1 << 40, 20, 5                      # units of k; bound for |e|; bits for each exponent in a coded monomial

# (same, order, others): the pair lies in class 0 (same) or in classes 0 and 1; order = classes by increasing time;
# others[r] = 1 if class r has leaves outside the pair
CASES = [(same, order, others + (1,)*(J-len(others)))
         for J in (1, 2, 3) for same in (True, False) if same or J > 1
         for order in permutations(range(J)) if all(order.index(r) < order.index(r+1) for r in ((1,) if same else (0,)) if r+1 < J)
         for others in product((0, 1), repeat=1 if same else 2)]
assert len(CASES) == 28

def det(M):                                      # expansion along rows, minors stored by their set of columns
    memo = {(): ONE}
    def d(cols):
        if cols not in memo:
            s, row = ZERO, M[len(M)-len(cols)]
            for t, q in enumerate(cols):
                if row[q] != 0: s += (-1)**t*row[q]*d(cols[:t]+cols[t+1:])
            memo[cols] = s
        return memo[cols]
    return d(tuple(range(len(M))))

def substitutions(case):                         # (masses by rate?, (u, v): u is replaced by u+v); usually none
    if case == (True, (1, 2, 0), (0, 1, 1)): return [(True, ("P2", "P3")), (True, ("P3", "P2"))]
    if case == (False, (2, 0, 1), (0, 0, 1)): return [(False, ("h1", "h2")), (False, ("h2", "h1"))]
    return [(False, None)]

def build(case, by_rate, split):
    """The bordered matrix with determinant R, and the data of the star for the test"""
    same, order, others = case; J = len(order); Y = dict(X); t = [ZERO]*J; c = ZERO
    if split: Y[split[0]] = X[split[0]]+X[split[1]]
    for k, r in enumerate(order): c = c+X["a%d" % (k+1)]; t[r] = c
    blocks = [(0, 2*ONE, Y["h1"])] if same else [(0, ONE, Y["h1"]), (1, ONE, Y["h2"])]     # class, number, mass
    blocks += [(r, 1+X["n%d" % (r+1)], Y["P%d" % (r+1)]) for r in range(J) if others[r]]
    if by_rate: blocks = [(r, n, n*t[r]*q) for r, n, q in blocks]
    s = X["w"]+sum((q for _, _, q in blocks), ZERO); A = []
    def g(r, skip=None):                         # product of t_r+t_l over the classes l other than r and skip
        f = ONE
        for l in range(J):
            if l not in (r, skip): f *= t[r]+t[l]
        return f
    for b, (r, n, q) in enumerate(blocks):       # row b of the system, times 2 g(r)
        yM = [(g(r) if r == l else 2*t[r]*g(r, l))*q2 for l, _, q2 in blocks]
        nW = n*(2*g(r)*X["w"]+sum(yM, ZERO))
        row = [-n*f for f in yM]; row[b] += nW+2*g(r)*q
        A.append(row+[s*t[r]*(nW-g(r)*q)])
    sK = sum((t[r]*(n*s-q) for r, n, q in blocks), ZERO); zeros = [ZERO]*(len(blocks)-2+same)
    last = [2*ONE]+zeros+[2*sK-s*t[0]] if same else [t[0], t[1]]+zeros+[(t[0]+t[1])*sK-s*t[0]*t[1]]
    return A+[last], (t, blocks, s)

def test(R, M, data, same):
    """Compares R with delta s det(A) (K-m) on a random star, m and K from their definitions, in rational numbers"""
    v = [random.choice((1, 1, 2, 3, 7, 20, 100)) if x[0] != "n" else random.choice((0, 1)) for x in NAMES]
    f = lambda q: fmpq(int(q(*v)))
    t, blocks, s = data; tau, mass = [], []
    for r, n, q in blocks: k = int(f(n).p); tau += [f(t[r])]*k; mass += [f(q)/k]*k
    N = len(tau); pi = [f(X["w"])/f(s)]+[q/f(s) for q in mass]; assert sum(pi) == 1
    Q = [[fmpq(0)]*(N+1) for _ in range(N+1)]
    for i in range(1, N+1): Q[i][0] = 1/tau[i-1]; Q[0][i] = pi[i]*Q[i][0]/pi[0]
    for i in range(N+1): Q[i][i] = -sum(Q[i])
    pairs = {p: k for k, p in enumerate(combinations(range(N+1), 2))}; B = [[fmpq(0)]*len(pairs) for _ in pairs]
    for (x, y), k in pairs.items():
        for z in range(N+1):
            if z != y: B[k][pairs[min(z, y), max(z, y)]] += Q[x][z]
            if z != x: B[k][pairs[min(z, x), max(z, x)]] += Q[y][z]
    m = fmpq_mat(B).solve(fmpq_mat(len(pairs), 1, [-1]*len(pairs)))[pairs[1, 2], 0]
    K = fmpq(0)                                  # sum of pi_y E_0 H_y
    for y in range(1, N+1):
        o = [x for x in range(N+1) if x != y]
        K += pi[y]*fmpq_mat([[Q[a][b] for b in o] for a in o]).solve(fmpq_mat(N, 1, [-1]*N))[0, 0]
    detA = fmpq_mat([[f(q) for q in row[:-1]] for row in M[:-1]]).det(); delta = fmpq(2) if same else tau[0]+tau[1]
    assert detA > 0 and f(R) == delta*f(s)*detA*(K-m) and m <= K

def propose(coef):
    """Rows (m, a, b, e, k): floating-point choice of pairs and weights, not trusted"""
    codes = np.array(sorted(coef), np.int64); c = np.array([float(coef[z]) for z in codes.tolist()])
    P, cP, N, cN = codes[c > 0], c[c > 0], codes[c < 0], -c[c < 0]; lP = np.log2(cP)
    look = lambda q: np.minimum(np.searchsorted(P, q), len(P)-1)
    def scan(z, top):                            # the pairs a+b = 2z with the largest products of coefficients
        q = 2*z-P[::-1]; j = look(q); i = np.nonzero(P[j] == q)[0]; j = j[i]; i = len(P)-1-i
        i, j = i[i < j], j[i < j]; o = np.argsort(-(lP[i]+lP[j]), kind="stable")[:top]
        return i[o], j[o]
    D, rows = Counter(), []                      # frequent differences m-a, taken from 60 negative terms
    for z in N[np.linspace(0, len(N)-1, min(60, len(N))).astype(int)]: D.update((z-P[scan(z, 60)[0]]).tolist())
    for d, _ in D.most_common(500):
        i, j = look(N-d), look(N+d); o = np.nonzero((P[i] == N-d) & (P[j] == N+d))[0]; rows.append((o, i[o], j[o]))
    few = np.bincount(np.concatenate([r[0] for r in rows]), minlength=len(N)) < 6
    for z in np.nonzero(few)[0]: i, j = scan(N[z], 24); rows.append((np.full(len(i), z), i, j))
    I, A, B = map(np.concatenate, zip(*rows)); v = (lP[A]+lP[B])/2-np.log2(cN[I])
    o = np.lexsort((-v, I)); I, A, B, v = I[o], A[o], B[o], v[o]
    o = np.arange(len(I))-np.searchsorted(I, I) < 24; I, A, B, v = I[o], A[o], B[o], v[o]     # the 24 best for each term
    e = np.clip(np.round((lP[A]-lP[B])/2), -E, E); v *= np.log(2)
    for _ in range(300):                         # multiplicative weights
        top = np.full(len(N), -np.inf); np.maximum.at(top, I, v); x = np.exp(v-top[I]); x /= np.bincount(I, x, len(N))[I]
        load = (np.bincount(A, x*cN[I]*2.**e, len(P))+np.bincount(B, x*cN[I]*2.**-e, len(P)))/2/cP
        if load.max() < .95: break
        v -= .5*np.log(np.maximum(np.maximum(load[A], load[B]), .05))
    k = np.ceil(x*S).astype(np.int64)
    return zip(*(z.tolist() for z in (N[I], P[A], P[B], e.astype(int), k)))

def verify(R):
    """Proves R >= 0 for nonnegative variables; returns the numbers of terms and of negative terms"""
    monoms = R.monoms(); assert monoms and max(map(max, monoms)) < 1 << (BITS-1)     # so sums of two codes have no carries
    sh = [1 << (BITS*i) for i in range(len(NAMES))]
    coef = {sum(map(int.__mul__, map(int, m), sh)): int(c) for m, c in zip(monoms, R.coeffs())}; assert len(coef) == len(monoms)
    neg = {m: 0 for m, c in coef.items() if c < 0}; use = {}
    for m, a, b, e, k in propose(coef) if neg else ():
        assert a+b == 2*m and k > 0 and abs(e) <= E
        u = -k*coef[m]; neg[m] += k; use[a] = use.get(a, 0)+(u << (E+e)); use[b] = use.get(b, 0)+(u << (E-e))
    assert all(k >= S for k in neg.values()), "a negative term is not covered"
    assert all(u <= 2*S*coef[a] << E for a, u in use.items()), "a positive coefficient is used too often"
    return len(coef), len(neg)

if __name__ == "__main__":
    random.seed(1); chosen = [int(z) for z in sys.argv[1:]] or range(1, len(CASES)+1)
    for z in chosen:
        case = same, order, others = CASES[z-1]
        for by_rate, split in substitutions(case):
            M, data = build(case, by_rate, split); R = det(M); terms, neg = verify(R)
            for _ in range(2): test(R, M, data, same)
            print("case %2d: pair in %s, t%s, others in classes %s%s%s: %d terms, %d negative, R >= 0" % (z,
                  "class 1" if same else "classes 1, 2", " <= t".join(str(r+1) for r in order),
                  ",".join(str(r+1) for r in range(len(order)) if others[r]) or "none", ", masses by rate" if by_rate else "",
                  ", %s >= %s" % split if split else "", terms, neg), flush=True)
    if set(chosen) == set(range(1, len(CASES)+1)):
        print("VERIFIED: m(x,y) <= K for all stars whose leaves have at most three different rates, any masses, any number of leaves")
