"""Smallest number of inputs. Every LP answer is certified in exact rational arithmetic (solution or Farkas vector)."""
from fractions import Fraction as F
from itertools import product
import numpy as np
from scipy.optimize import linprog
def feas(A, b):
    """exists real w with A w >= b ? exact certificate either way"""
    A = [list(r) for r in A]; k = len(A[0])
    r = linprog(np.zeros(k), A_ub=-np.array(A, float), b_ub=-np.array(b, float), bounds=[(None, None)]*k, method="highs-ds")
    if r.status == 0:
        w = [F(v).limit_denominator(1000) for v in r.x]
        assert all(sum(a*v for a, v in zip(row, w)) >= c for row, c in zip(A, b)); return w
    M = np.array([[row[j] for row in A] for j in range(k)]+[list(b)], float)
    r = linprog(np.zeros(len(A)), A_eq=M, b_eq=[0]*k+[1], bounds=[(0, None)]*len(A), method="highs-ds"); assert r.status == 0
    l = [F(v).limit_denominator(1000) for v in r.x]
    assert min(l) >= 0 and all(sum(x*row[j] for x, row in zip(l, A)) == 0 for j in range(k)) and sum(x*c for x, c in zip(l, b)) > 0
    return None
def partitions(n):
    def rec(i, lab):
        if i == n: yield tuple(lab); return
        for c in range(max(lab, default=-1)+2): yield from rec(i+1, lab+[c])
    return rec(0, [])
def eq_rows(n, X, pi):
    rows = []
    for a in range(n):
        for b in range(a):
            if pi[a] == pi[b]: d = [x[a]-x[b] for x in X]; rows += [d, [-v for v in d]]
    return rows
def support(n, X, pi):
    """patterns of X usable with positive multiplicity when inputs in one block must have equal counts"""
    X = list(X); E = eq_rows(n, X, pi); I = [[int(i == j) for j in range(len(X))] for i in range(len(X))]
    return [x for i, x in enumerate(X) if feas(E+I, [0]*len(E)+[int(i == j) for j in range(len(X))]) is not None]
def sep(P, N, pi, nonneg):
    k = max(pi)+1; col = lambda x: [sum(v for v, c in zip(x, pi) if c == b) for b in range(k)]
    if not P or not N: return True
    A = [[p-q for p, q in zip(col(x), col(u))] for x in P for u in N]; b = [1]*len(A)
    if nonneg: A += [[int(i == j) for j in range(k)] for i in range(k)]; b += [0]*k
    return feas(A, b) is not None
def search(n, nonneg_task, nonneg_rule):
    cube = list(product((0, 1), repeat=n)); full = tuple(range(n)); nf = bad = 0
    for bits in product((0, 1), repeat=2**n):
        P = [x for x, v in zip(cube, bits) if v]; N = [x for x, v in zip(cube, bits) if not v]
        if not sep(P, N, full, nonneg_task): continue
        nf += 1
        for pi in partitions(n):
            if len(set(pi)) == n: continue
            if not sep(support(n, P, pi), support(n, N, pi), pi, nonneg_rule): bad += 1
    print(f"n={n} nonneg task={nonneg_task} nonneg rule={nonneg_rule}: threshold functions {nf}, failing (function, partition) pairs {bad}"); return nf, bad
assert search(1, False, False)[1] == 0
assert search(2, False, False) == (14, 0)
assert search(2, True, True)[1] == 0
assert search(3, True, False)[1] == 0
assert search(3, True, True)[1] == 0
nf, bad = search(3, False, False); assert nf == 104 and bad > 0
# the two minimal tasks
d = lambda w, x: sum(a*b for a, b in zip(w, x))
P, N = [(1,0,0), (0,1,1)], [(0,0,0), (1,1,0)]
assert min(d((2,-2,4), x) for x in P) > 1 > max(d((2,-2,4), x) for x in N) and not sep(P, N, (0,0,1), False)
P, N = [(1,1,0,1), (1,0,1,0)], [(1,0,0,1), (0,0,1,0)]
assert min(d((1,1,2,1), x) for x in P) > F(5,2) > max(d((1,1,2,1), x) for x in N) and not sep(P, N, (0,1,2,2), False)
print("ALL OK")
