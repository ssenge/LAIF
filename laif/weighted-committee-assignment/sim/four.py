"""One-step lemma of Theorem C (m = 4) in linear real arithmetic. "unsat" means that the lemma holds for all real parameters."""
import sys
from z3 import *
from itertools import combinations, permutations
M = range(4); PR = list(combinations(M, 2))
box = lambda s: And([And(s[i] <= 1, s[i] >= -1) for i in M])
W = lambda s: And(box(s), And([s[i] + s[j] >= -1 for i, j in PR]))       # sum 0: also gives <= 1
def II(u, v):      # v = u + delta(e_i - e_j), 0<delta<=1, {i,l} low in u, {j,l} low in v
    return And(box(u), box(v), Or([And(v[i] > u[i], v[i] - u[i] <= 1, *[v[r] == u[r] for r in M if r not in (i, j)],
               Or([And(u[i] + u[l] < -1, v[j] + v[l] < -1) for l in M if l not in (i, j)])) for i, j in permutations(M, 2)]))
def start(kind, S):
    a = Reals('a0 a1 a2 a3'); d = Real('d'); u = Reals('u0 u1 u2 u3')
    S.add(d > 0, d <= 1, *[And(0 <= t, t <= d) for t in a], Sum(u) == 0)
    if kind == 'W': S.add(W(u)); return a, d, [list(u)]
    e = Real('e'); v = [u[0] + e, u[1] - e, u[2], u[3]]                    # WLOG i=0, j=1, l=2
    S.add(e > 0, e <= 1, box(u), box(v), u[0] + u[2] < -1, v[1] + v[2] < -1); return a, d, [list(u), v]
def reach(ss, a, d, k): return [[s[i] - a[i] + (d if i in T else 0) for i in M] for s in ss for T in combinations(M, k)]
if __name__ == '__main__':
    for kind in ('W', 'II'):
        for k in (1, 2, 3):
            S = SolverFor('QF_LRA'); a, d, ss = start(kind, S); S.add(Sum(a) == k * d); R = reach(ss, a, d, k)
            assert S.check() == sat                                        # hypotheses satisfiable
            for r in R: S.add(Not(W(r)))
            if len(sys.argv) < 2: 
                for r, t in combinations(R, 2): S.add(Not(II(r, t)))       # II is symmetric (all ordered i,j)
            open(f'smt_{kind}_{k}.smt2', 'w').write('(set-logic QF_LRA)\n' + S.to_smt2())
            c = S.check(); assert c == unsat or len(sys.argv) > 1; print(kind, k, c, S.model() if c == sat else '', flush=True)
