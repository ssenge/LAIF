# Find the integer multipliers again for a stored case tree (made by pack.py). usage: refill.py path|mix q P Q tree.xz out.gz
# Floating point only proposes the multipliers; verify_path.py / lazyverify.py then check every leaf and the cover with integers.
import sys, json, gzip, tempfile, os
kind, q, P, Q, src, out = sys.argv[1:]
from pack import unpack
sys.argv = ['x', q, P, Q]+([] if kind == 'path' else [os.path.join(tempfile.mkdtemp(), 'unused'), '1e9'])
if kind == 'path':
    import search_path as S
    step = lambda st, d: (st, S.rows_of(tuple(d))); size = lambda lp: len(lp.tags)
else:
    import lazytree as S
    step = lambda st, da: next((fs, r) for a, fs, r in S.kids(st, da[0]) if a == da[1]); size = lambda lp: len(lp.rows)
def again(lp):                             # the proposal did not survive rounding: solve this leaf from scratch, then with smaller tolerances and other simplex variants
    for tol, strategy in ((1e-7, 0), (1e-10, 1), (1e-10, 4), (1e-9, 4), (1e-8, 1), (1e-8, 4)):
        for o, v in (('primal_feasibility_tolerance', tol), ('dual_feasibility_tolerance', tol), ('simplex_strategy', strategy)): lp.h.setOptionValue(o, v)
        lp.h.clearSolver(); lp.solve(); c = S.certificate(lp)
        if c is not None: break
    for o, v in (('primal_feasibility_tolerance', 1e-7), ('dual_feasibility_tolerance', 1e-7), ('simplex_strategy', 1)): lp.h.setOptionValue(o, v)
    if c is None: print('no multipliers for', json.dumps(p))
    return c
lp = S.LP(); old = []; states = [[]]; sizes = [size(lp)]; n = bad = 0
with gzip.open(out, 'wt') as o:
    for p in unpack(src):
        k = 0
        while k < min(len(p), len(old)) and p[k] == old[k]: k += 1
        lp.cut(sizes[k]); del states[k+1:], sizes[k+1:]
        for d in p[k:]: st, rows = step(states[-1], d); lp.add(rows); states.append(st); sizes.append(size(lp))
        lp.solve(); c = S.certificate(lp)
        if c is None: c = again(lp)
        n += 1; bad += c is None; old = p; o.write(json.dumps([p, c or 'open' if kind == 'path' else c or [['open', 0]]])+'\n')
print(kind, 'q', q, os.path.basename(src), n, 'leaves,', bad, 'without multipliers'); sys.exit(bad > 0)
