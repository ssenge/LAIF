"""Exact checks for Theorems 1, 2, the i.i.d. version, the 14-example task and the perceptron bound."""
import random
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial
dot = lambda w, x: sum(a*b for a, b in zip(w, x))
def ok(w, th, P, N): return all(dot(w, x) > th for x in P) and all(dot(w, x) < th for x in N)
def separable_any_th(w, P, N): return min(dot(w, x) for x in P) > max(dot(w, x) for x in N)

def task(K):
    """inputs: 0=alpha, 1=beta, 2..K+1 = a_k, K+2..2K+1 = b_k"""
    n = 2*K+2; v = lambda *s: tuple(int(i in s) for i in range(n))
    a = lambda k: 2+k; b = lambda k: 2+K+k
    P = [v(0, 1, b(k)) for k in range(K)] + [v(0, a(k)) for k in range(K)]
    N = [v(0, b(k)) for k in range(K)] + [v(a(k)) for k in range(K)]
    return n, P, N

for K in range(1, 5):
    n, P, N = task(K); m = len(P)
    assert len(set(P+N)) == 4*K and ok((1, 1)+(2,)*K+(1,)*K, F(5, 2), P, N)
    J = range(2, n)
    assert all(sum(x[j] for x in P) == 1 == sum(x[j] for x in N) for j in J)
    r = {j: next(i for i, x in enumerate(P) if x[j]) for j in J}
    s = {j: next(i for i, x in enumerate(N) if x[j]) for j in J}
    assert len(set(r.values())) == len(set(s.values())) == 2*K
    # every permutation rho of J (a sample for K>2) is induced by a class-preserving permutation of the examples
    rhos = list(permutations(J)) if K <= 2 else [random.Random(i).sample(list(J), 2*K) for i in range(200)]
    for rho in rhos:
        rho = dict(zip(J, rho)); tp = {r[rho[j]]: r[j] for j in J}; tn = {s[rho[j]]: s[j] for j in J}
        for j in J:
            assert all(P[tp[i]][j] == P[i][rho[j]] for i in range(m)) and all(N[tn[i]][j] == N[i][rho[j]] for i in range(m))

# Theorem 2 is tight: deterministic common rule, constant threshold 5/2, all class-preserving orders
def g(cp, cn, K):
    p, q = sum(cp), sum(cn)
    if (p, q) == (1, 1): return 2 if cp.index(1) < K else 1
    return 1
for K in (1, 2):
    n, P, N = task(K); good = tot = 0
    for sp in permutations(P):
        for sn in permutations(N):
            w = [g([x[j] for x in sp], [x[j] for x in sn], K) for j in range(n)]
            tot += 1; good += ok(w, F(5, 2), P, N)
            assert ok(w, F(5, 2), P, N) == separable_any_th(w, P, N)
    assert F(good, tot) == F(1, comb(2*K, K)); print("K", K, "best success", F(good, tot))

# Theorem 2, heterogeneous rules: random tables g_i, exact success over all orders and labellings, K=1
n, P, N = task(1); rnd = random.Random(1); best = 0
for trial in range(300):
    tab = {}; good = tot = 0
    G = lambda i, c: tab.setdefault((i, c), rnd.randint(-6, 6))
    for sp in permutations(P):
        for sn in permutations(N):
            for pi in permutations(range(n)):      # channel i carries task input pi[i]
                w = [0]*n
                for i in range(n): w[pi[i]] = G(i, tuple(x[pi[i]] for x in sp+sn))
                tot += 1; good += separable_any_th(w, P, N)
    best = max(best, F(good, tot)); assert F(good, tot) <= F(1, 2)
print("heterogeneous rules, best success seen", best)

# expected error: 1/(#subsets) * sum over label sequences of (K - max of walk) = K-(4^K/C-1)/2
for K in range(1, 8):
    tot = 0
    for A in combinations(range(2*K), K):
        h = mx = 0
        for i in range(2*K): h += 1 if i in A else -1; mx = max(mx, h)
        tot += K-mx
    assert F(tot, comb(2*K, K)) == K - (F(4**K, comb(2*K, K))-1)/2
    print("K", K, "error rate >=", F(1, 4)-(F(4**K, comb(2*K, K))-1)/(8*K))

# i.i.d. samples, K=1, T=4: swapping x1<->x2, u1<->u2 is a bijection of sequences that swaps the histories of inputs 2 and 3
S = P+N; tau = {0: 1, 1: 0, 2: 3, 3: 2}
for e in product(range(4), repeat=4):
    f = [tau[i] for i in e]
    assert [i < 2 for i in e] == [i < 2 for i in f]
    assert [S[i][2] for i in f] == [S[i][3] for i in e] and [S[i][3] for i in f] == [S[i][2] for i in e]

# family remark: two tasks (n=5), each with a count-constant separator, no common one
A = ([(1,1,0,0,1), (1,0,1,1,0)], [(1,0,0,0,1), (0,0,1,1,0)])
B = ([(1,1,0,1,1), (1,0,1,0,0)], [(1,0,0,1,1), (0,0,1,0,0)])
cnt = lambda T: [(sum(x[j] for x in T[0]), sum(x[j] for x in T[1])) for j in range(5)]
assert cnt(A) == cnt(B) == [(2,1), (1,0), (1,1), (1,1), (1,1)]
assert separable_any_th((3,2,1,1,1), *A) and separable_any_th((2,2,-1,-1,-1), *B) and separable_any_th((1,2,3,1,1), *B)
# x2-u1 forces f(1,1)>0 for A and <0 for B
assert [p-q for p, q in zip(A[0][1], A[1][0])] == [0,0,1,1,-1] and [p-q for p, q in zip(B[0][1], B[1][0])] == [0,0,1,-1,-1]

# projected perceptron on nonnegative weights: error count within the bound of Theorem 9
for K in (1, 2, 5):
    n, P, N = task(K); u = [1, 1]+[2]*K+[1]*K+[F(5, 2)]; gam = F(1, 2)
    ex = [(x+(-1,), 1) for x in P]+[(x+(-1,), -1) for x in N]; R2 = max(dot(x, x) for x, _ in ex)
    w = [0]*(n+1); err = 0
    while True:
        bad = 0
        for x, y in ex:
            if y*dot(w, x) <= 0:
                w = [a+y*b for a, b in zip(w, x)]; w = [max(0, a) for a in w[:-1]]+w[-1:]; bad += 1
        err += bad
        if not bad: break
    assert ok(w[:-1], w[-1], P, N) and min(w[:-1]) >= 0 and err <= R2*dot(u, u)/gam**2
    print("perceptron K", K, "errors", err, "bound", R2*dot(u, u)/gam**2)
print("ALL OK")
