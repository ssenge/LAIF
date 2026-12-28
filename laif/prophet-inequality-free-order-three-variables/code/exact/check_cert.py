"""Re-check certificates.   python3 -I check_cert.py FILE...  [--all] [--points K]
Per file: SHA-256, the cell list of the shard, that the leaf boxes tile every cell exactly, and an exact re-evaluation of every leaf.
--all: the files together must be the N shards of one N, so that they cover all 4352 cells.
--points K: also K random exact points per leaf against the separate point formula ref.py."""
import sys, os, json, argparse, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from bound import bound
from cells import CELLS, NC, shard_cells
from ref import refM
from verify import leaf_hash

def tiles(L, H, boxes):
    """True iff the boxes tile [L,H] by midpoint bisection: one box equal to it, or a coordinate whose midpoint no box crosses,
    with both halves tiled.  True implies: union = [L,H] and disjoint interiors."""
    st = [(L, H, boxes)]
    while st:
        L, H, bs = st.pop()
        if len(bs) == 1:
            if bs[0] != (L, H): return False
            continue
        if not bs: return False
        for i in range(7):
            if H[i] == L[i]: continue
            m = (L[i]+H[i])/2
            if all(b[1][i] <= m or b[0][i] >= m for b in bs): break
        else: return False
        st.append((L, H[:i]+(m,)+H[i+1:], [b for b in bs if b[1][i] <= m]))
        st.append((L[:i]+(m,)+L[i+1:], H, [b for b in bs if b[1][i] > m]))
    return True

def check(fn, margin, points, rng):
    c = json.load(open(fn)); neg = -F(margin)
    assert c['format'] == 'lemma4-exact-1' and c['status'] == 'VERIFIED' and c['drop'] == '' and not c['failures'], 'status'
    assert F(c['margin']) >= F(margin) > 0, 'margin'
    if c['complete_shard']: assert c['cells'] == shard_cells(c['shard'], c['of']), 'cell list'
    assert c['n_leaves'] == len(c['leaves']) and leaf_hash(c['leaves']) == c['sha256'], 'sha256'
    by = {k: [] for k in c['cells']}; adm = 0
    for k, box, lab in c['leaves']:
        lo = tuple(F(p) for p, q in box); hi = tuple(F(q) for p, q in box)
        chart, part = CELLS[k][:2]; by[k].append((lo, hi))
        b = bound(lo, hi, chart, part, -F(c['margin']))
        if lab.startswith('I:'): assert b[0] == 'I', ('leaf not infeasible', k, box)
        else: assert (b[0] == 'I' or b[1] <= F(lab)) and F(lab) <= neg, ('leaf bound', k, box)
        for _ in range(points):
            pt = [p+(q-p)*F(rng.randrange(1025), 1024) for p, q in zip(lo, hi)]
            m = refM(pt, chart, part)
            if m is not None:
                adm += 1; assert not lab.startswith('I:') and m <= F(lab), ('POINT VIOLATES LEAF', k, pt)
    for k in by: assert tiles(CELLS[k][2], CELLS[k][3], by[k]), ('cell not tiled', k)
    print('OK %s: %d cells tiled, %d leaves re-evaluated%s' % (fn, len(by), len(c['leaves']), ', %d admissible points' % adm if points else ''), flush=True)
    return c

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('files', nargs='+'); ap.add_argument('--all', action='store_true')
    ap.add_argument('--margin', default='1/1000000'); ap.add_argument('--points', type=int, default=0)
    a = ap.parse_args(); rng = random.Random(1)
    if not __debug__: sys.exit('do not run with -O')
    seen = []; ofs = set(); total = 0; comp = True
    for f in a.files:
        c = check(f, a.margin, a.points, rng); seen += c['cells']; ofs.add(c['of']); total += c['n_leaves']; comp &= c['complete_shard']
    if a.all:
        assert comp and len(ofs) == 1 and len(a.files) == ofs.pop() and sorted(seen) == list(range(NC)), 'shards do not cover all cells'
        print('ALL %d CELLS COVERED, %d leaves: M <= -%s on the whole admissible set' % (NC, total, a.margin))
