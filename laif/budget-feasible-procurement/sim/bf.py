"""Deterministic truthful budget-feasible procurement, public values v, budget M (integer units).
A mechanism restricted to finitely many cost points is a 0/1 table x[i][c], monotone in c_i, and the thresholds of all winners sum to <= M.
kind 'L': costs are the points P (integers, last index = 'cost above budget'). UNSAT => every mechanism has ratio > r  (rigorous lower bound).
kind 'U': costs in cells ((j-1)/m, j/m], cell 1 contains 0. SAT => a mechanism with ratio <= r exists for all real costs."""
import itertools, sys, time
from fractions import Fraction as F
from pysat.solvers import Solver
class Table:
    def __init__(s, n, P, M, kind='L'):
        s.n, s.P, s.M, s.kind = n, P, M, kind
        k = len(P); s.k = k; s.cs = list(itertools.product(range(k+1), repeat=n))   # index k = unaffordable
        s.id = {c: t for t, c in enumerate(s.cs)}
        s.step = [(k+1)**(n-1-i) for i in range(n)]
        s.subs = [S for q in range(1, n+1) for S in itertools.combinations(range(n), q)]
        cost = P if kind == 'L' else [p-1 for p in P]; cap = M if kind == 'L' else M-1
        s.base = []; s.fam = []                       # fam[c] = bitmask-list of affordable sets
        for t, c in enumerate(s.cs):
            for i in range(n):
                if c[i] == k: s.base.append([-s.x(i, t)])
                elif c[i] > 0: s.base.append([-s.x(i, t), s.x(i, t-s.step[i])])
            s.fam.append([S for S in s.subs if all(c[i] < k for i in S) and sum(cost[c[i]] for i in S) <= cap])
            for S in s.subs:
                if len(S) >= 2 and all(c[i] < k for i in S): s.budget(t, c, S)
    def x(s, i, t): return t*s.n+i+1
    def budget(s, t, c, S):
        P, M = s.P, s.M
        if sum(P[c[i]] for i in S) > M: s.base.append([-s.x(i, t) for i in S]); return
        i0 = S[-1]
        for a in itertools.product(*[range(c[i], s.k) for i in S[:-1]]):
            r = M-sum(P[q] for q in a)                # last one needs P > r, minimal such index
            b = next((q for q in range(c[i0], s.k) if P[q] > r), None)
            if b is None: continue
            full = a+(b,)
            # keep only minimal vectors
            if any(q > c[i] and sum(P[z] for z in full)-P[q]+P[q-1] > M for q, i in zip(full, S)): continue
            s.base.append([-s.x(i, t+(q-c[i])*s.step[i]) for q, i in zip(full, S)])
    def solve(s, v, r, model=False, name='cadical153'):
        """v, r exact (Fraction or int) or floats with a safe margin chosen by the caller: allowed T iff v(T)*r >= opt"""
        val = {S: sum(v[i] for i in S) for S in s.subs}; val[()] = 0
        cache = {}; cl = []
        for t in range(len(s.cs)):
            if not s.fam[t]: continue
            o = max(val[S] for S in s.fam[t])
            if o not in cache:
                bad = [set(T) for T in val if val[T]*r < o]
                mx = [T for T in bad if not any(T < U for U in bad)]
                cache[o] = [[i for i in range(s.n) if i not in T] for T in mx]
            for K in cache[o]: cl.append([s.x(i, t) for i in K])
        with Solver(name=name, bootstrap_with=s.base) as S:
            S.append_formula(cl); ok = S.solve()
            if model and ok:
                m = S.get_model(); return {c: tuple(i for i in range(s.n) if m[s.x(i, t)-1] > 0) for t, c in enumerate(s.cs)}
            return ok
    def best(s, v, lo=1):
        """smallest ratio v(S)/v(T) that is feasible on this table"""
        vals = sorted({sum(v[i] for i in S) for S in s.subs}); R = sorted({a/b for a in vals for b in vals if a >= b and a/b >= lo})
        lo, hi = 0, len(R)-1
        while lo < hi:
            mid = (lo+hi)//2
            if s.solve(v, R[mid]): hi = mid
            else: lo = mid+1
        return R[lo]
def uni(n, m, kind='L'): return Table(n, list(range(0 if kind == 'L' else 1, m+1)), m, kind)
if __name__ == '__main__':
    # self-check: two sellers (a,1) have the exact value (a+1)/a; three sellers with values 1.4,1,1 give > 2.4
    for m in (3, 4):
        A = uni(2, m); B = uni(2, m, 'U')
        for a in (F(1), F(3, 2), F(3)): assert A.best((a, F(1))) == B.best((a, F(1))) == (a+1)/a
    for m in (3, 4, 5, 6):
        A = uni(3, m); B = uni(3, m, 'U'); print(m, [(float(A.best(v)), float(B.best(v))) for v in ((F(7, 5), F(1), F(1)), (F(1), F(1), F(1)))])
