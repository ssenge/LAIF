"""Exact checks for the statements in proofs/PROOFS.md. Usage: check.py [examples|criterion|information|all]"""
import random, sys
from fractions import Fraction as F
from itertools import combinations
import numpy as np
from scipy.optimize import linprog

def pairs(objs):                      # hidden neurons = pairs of features contained in some object; activity 0 or 1
    fs = sorted(set(''.join(objs)))
    assert all(2*len(o) <= len(fs) for o in objs), 'Assumption 8, inputs'
    cols = [[F(int(a in o and b in o)) for o in objs] for a, b in combinations(fs, 2)]
    return [c for c in cols if any(c)]
def disc(c, k, cls, a=1, b=1):
    m = [sum(c[o] for o in q)/F(len(q)) for q in cls]
    return a*m[k] - b*sum(x for i, x in enumerate(m) if i != k)/(len(cls)-1)
def limit(cols, cls, a=1, b=1):       # uniform weights on the argmax
    W = []
    for k in range(len(cls)):
        d = [disc(c, k, cls, a, b) for c in cols]; e = [x == max(d) for x in d]
        W.append([F(int(x), sum(e)) for x in e])
    return W
def margins(W, cols, cls):
    out = {}
    for k, q in enumerate(cls):
        for o in q:
            r = [sum(w*c[o] for w, c in zip(v, cols)) for v in W]
            out[o] = r[k] - max(x for i, x in enumerate(r) if i != k)
    return out
def pure(cols, cls, k): return [c for c in cols if not any(c[o] for i, q in enumerate(cls) if i != k for o in q)]
def strong_exists(cols, cls): return all(all(any(c[o] for c in pure(cols, cls, k)) for o in q) for k, q in enumerate(cls))
def strong(W, cols, cls):
    return all((sum(w*c[o] for w, c in zip(W[k], cols)) > 0) == (o in q) for k, q in enumerate(cls) for p in cls for o in p)
def a8(cols): return all(2*sum(c[o] > 0 for c in cols) <= len(cols) for o in range(len(cols[0])))
def sets(ss, n): return [[F(int(o in s)) for o in range(n)] for s in ss]

def examples():
    f = F(1, 2); n9 = F(9, 10)
    rates = [dict(a=n9, b=n9, d=f), dict(a=f, b=f, c=f), dict(e=n9, f=n9)]
    graded = [c for c in ([r.get(x, 0)*r.get(y, 0) + F(0) for r in rates] for x, y in combinations('abcdef', 2)) if any(c)]
    T = {'E1': (pairs(['abf', 'cef', 'ef', 'df']), [[0, 1, 2], [3]], 0, F(0)),
         'E2': (pairs(['adfgj', 'bcdej', 'bceij', 'cdehj']), [[0, 1], [2, 3]], 1, F(-1, 11)),
         'E3': (sets([{0}, {0}, {0}, {1}, {2}, {3}, {1, 2, 3}], 4), [[0, 2], [1, 3]], 2, F(-1, 12)),
         'E4': (pairs(['abc', 'abd', 'abe', 'fg', 'fgh']), [[0, 1], [2, 3, 4]], 2, F(-1)),
         'E5': (graded, [[0], [1, 2]], 1, F(-1, 4))}
    for name, (cols, cls, o, m) in T.items():
        assert a8(cols) and strong_exists(cols, cls)
        M = margins(limit(cols, cls), cols, cls); assert M[o] == m <= 0, (name, M)
        assert strong(limit(cols, cls, 0, 1), cols, cls)
        print(name, 'neurons', len(cols), 'margins of the limit weights', [str(M[i]) for i in sorted(M)], '| loss-only: strongly feasible')
    cols, cls, *_ = T['E3']                                   # wrong at every tau
    for tau in np.geomspace(1e-3, 50, 200):
        W = [np.exp(tau*(np.array([float(disc(c, k, cls)) for c in cols])-.5)) for k in (0, 1)]
        a = np.array([float(c[2]) for c in cols]); x = [w@a/w.sum() for w in W]; assert x[0] < x[1]
    cols, cls = pairs(['ab', 'abx', 'cd', 'efg']), [[0, 1, 2], [3]]; assert a8(cols) and strong_exists(cols, cls)      # Theorem 7
    for a in range(-6, 7):
        for b in range(-6, 7): assert (min(margins(limit(cols, cls, a, b), cols, cls).values()) > 0) == (a == 0 < b)
    s = [[F(int(j in o)) for o in ({3, 4}, {2, 4}, {1, 2}, {2, 3})] for j in (1, 2, 3, 4)]                               # scope example
    assert min(margins(limit(s, [[0, 1], [2, 3]]), s, [[0, 1], [2, 3]]).values()) > 0
    assert min(margins(limit(s, [[0, 1], [2, 3]], 0, 1), s, [[0, 1], [2, 3]]).values()) == 0
    s, c = sets([{0, 1}, {2}, {2}, {0, 3}, {1, 3}, {2, 3}], 4), [[0, 1, 2], [3]]; assert a8(s) and not strong_exists(s, c)
    assert margins(limit(s, c), s, c)[2] == F(-1, 3) and sorted(margins(limit(s, c, 0, 1), s, c).values()) == [F(1, 15), F(2, 15), F(2, 15), F(3, 5)]
    print('E3 wrong at 200 values of tau; Theorem 7 on a 13 x 13 grid; scope examples: ok')

def criterion(runs=6000):
    rng = random.Random(1); n_ok = n_lim = n_cor = 0
    while n_ok < runs:
        n = rng.randint(2, 7); K = rng.randint(2, min(3, n)); lab = list(range(K)) + [rng.randrange(K) for _ in range(n-K)]
        cls = [[o for o in range(n) if lab[o] == k] for k in range(K)]
        cols = [{o for o in range(n) if rng.random() < .35} for _ in range(rng.randint(2, 6))] + [set(rng.sample(q, rng.randint(1, len(q)))) for q in cls for _ in range(2)]
        cols = sets([c for c in cols if c], n)
        if not strong_exists(cols, cls): continue
        n_ok += 1; ok = cor = True
        for k, q in enumerate(cls):
            P = pure(cols, cls, k); m = max(sum(c) for c in P); imp = [c for c in cols if c not in P]
            ok &= all(len(q)*disc(c, k, cls) < m for c in imp) and all(any(c[o] for c in P if sum(c) == m) for o in q)
            cor &= all(sum(c[o] for o in q) <= m for c in imp) and all(any(c[o] for c in P if sum(c) == m) for o in q)
        assert ok == strong(limit(cols, cls), cols, cls) and (ok or not cor)
        g = [[x*F(rng.randint(1, 9), 9) for x in c] for c in cols]                                                       # graded values
        assert strong(limit(cols, cls, 0, 1), cols, cls) and strong(limit(g, cls, 0, 1), g, cls)
        n_lim += ok; n_cor += cor
    print(f'{runs} random problems with a strongly feasible family: Theorem 2 agrees on all; limit of [1] strongly feasible on {n_lim}, Corollary 3 applies to {n_cor}; loss-only rule on all')

def separate(A, cls):                 # exact correct weights from a linear program, rounded to fractions
    K, J = len(cls), len(A[0]); R = []
    for k, q in enumerate(cls):
        for o in q:
            for l in range(K):
                if l != k:
                    r = np.zeros(K*J+1); r[k*J:(k+1)*J] = [-float(x) for x in A[o]]; r[l*J:(l+1)*J] = [float(x) for x in A[o]]; r[-1] = 1; R.append(r)
    E = np.zeros((K, K*J+1))
    for k in range(K): E[k, k*J:(k+1)*J] = 1
    c = np.zeros(K*J+1); c[-1] = -1
    s = linprog(c, A_ub=np.array(R), b_ub=np.zeros(len(R)), A_eq=E, b_eq=np.ones(K), bounds=[(0, None)]*(K*J)+[(None, None)], method='highs')
    W = []
    for k in range(K):
        w = [F(max(x, 0)).limit_denominator(1000) for x in s.x[k*J:(k+1)*J]]; W.append([x/sum(w) for x in w])
    m = min(margins(W, [list(c) for c in zip(*A)], cls).values()); assert m > 0; return m
def information():
    P = [{1}, {2, 4}, {1, 3}, {5}]; Q = [{1, 2}, {4}, {1}, {3, 5}]; cls = [[0, 1], [2, 3]]
    A, B = ([[F(int(j in o)) for j in range(1, 6)] for o in X] for X in (P, Q))
    for q in cls:
        for j in range(5): assert sorted(A[o][j] for o in q) == sorted(B[o][j] for o in q)
    print('Theorem 8: same one-neuron distributions, margins', separate(A, cls), separate(B, cls))
    A = [[F(x) for x in r] for r in ([2,0,4,0,0,0], [0,1,2,0,0,0], [0,4,4,0,0,0], [3,0,4,0,0,0], [0,0,1,1,0,0], [0,0,0,2,0,0], [0,0,0,0,4,0], [0,0,0,0,0,4])]
    assert a8([list(c) for c in zip(*A)])
    parts = [[[1,6],[3,7],[2,4],[0,5]], [[0,6],[1,3],[2,4],[5,7]], [[2,6],[1,3],[4,7],[0,5]]]
    ineq = [('g','h',4,4,0), ('h','g',5,2,0), ('f','g',1,4,1), ('g','f',2,1,1), ('f','h',3,2,2), ('h','f',0,3,2)]       # (winner, loser, object, factor, partition)
    name = {'f': [1,3], 'g': [2,4], 'h': [0,5]}
    S = {x: [F(0)]*6 for x in 'fgh'}
    for a, b, o, c, i in ineq:
        assert o in name[a] and name[a] in parts[i] and name[b] in parts[i]
        S[a] = [x + c*y for x, y in zip(S[a], A[o])]; S[b] = [x - c*y for x, y in zip(S[b], A[o])]
    assert not any(any(v) for v in S.values())
    print('Theorem 9: certificate exact, margins of 4a', *('%.4f' % float(separate(A, p)) for p in parts))

if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'all'
    for f in (examples, criterion, information):
        if what in ('all', f.__name__): f()
