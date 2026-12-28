# Exact check that no candidate of a matrix is mixture-unblanketed at lam = P/Q. usage: mixbarrier.py matrix.json P Q [out.json]
# matrix.json: list of rows of D (numbers; or {"N":..., "D": integers}). D is rounded to integers over N = 10^6; floating point only finds the weights nu on cuts, the inequalities are checked with integers.
import sys, json, itertools, numpy as np, highspy
P, Q = int(sys.argv[2]), int(sys.argv[3]); raw = json.load(open(sys.argv[1])); N = 10**6
if isinstance(raw, dict) and 'N' in raw: N, D = raw['N'], raw['D']
else:
    raw = raw['D'] if isinstance(raw, dict) else raw; m = len(raw); D = [[0]*m for _ in range(m)]
    for a in range(m):
        for b in range(a+1, m): D[a][b] = round(float(raw[a][b])*N); D[b][a] = N-D[a][b]
m = len(D); C = range(m)
assert all(D[a][b]+D[b][a] == N and D[a][b] >= 0 for a in C for b in C if a != b)
slack = min(D[a][b]+D[b][c]-D[a][c] for a, b, c in itertools.permutations(C, 3)); assert slack >= 0, ('triangle constraint violated', slack)
def cuts(i, j):
    o = [x for x in C if x not in (i, j)]
    for s in range(1 << len(o)):
        U = {i} | {x for b, x in enumerate(o) if s >> b & 1}; R = [y for y in C if y not in U]
        yield sorted(U), min(D[j][u] for u in U), {k: max(max(D[k][y], D[i][y]) for y in R) if k in U else D[i][k] for k in C if k != j}
bad = {}
for j in C:
    for i in C:
        if i == j or j in bad: continue
        cs = list(cuts(i, j)); ks = [k for k in C if k != j]; n = len(cs); h = highspy.Highs(); h.setOptionValue('output_flag', False); h.addVars(n+1, np.r_[np.zeros(n), -9.], np.r_[np.ones(n), 9.]); h.changeColCost(n, -1.)
        ix = np.arange(n+1, dtype=np.int32); h.addRow(1., 1., n, ix[:n], np.ones(n))
        for k in ks: h.addRow(0., highspy.kHighsInf, n+1, ix, np.r_[[(mu-P/Q*r[k])/N for _, mu, r in cs], -1.])
        h.run(); nu = [max(0, round(x*10**9)) for x in list(h.getSolution().col_value)[:n]]
        if all(sum(y*(Q*mu-P*r[k]) for y, (_, mu, r) in zip(nu, cs) if y) > 0 for k in ks): bad[j] = dict(i=i, cuts=[[y, U] for y, (U, _, _) in zip(nu, cs) if y])
assert len(bad) == m, 'a candidate is good or not decided: '+str(set(C)-set(bad))
print('m = %d: (T) holds, every candidate is mixture-bad at lambda = %d/%d (integers); i(j) =' % (m, P, Q), [bad[j]['i'] for j in C])
if len(sys.argv) > 4: json.dump(dict(N=N, D=D, lam=[P, Q], bad=bad), open(sys.argv[4], 'w'))
