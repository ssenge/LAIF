"""Test (no proof role): bound.py against ref.py on random boxes around random admissible points, all early exits off.
python3 -I test_points.py [boxes per chart/part]"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from bound import bound
from ref import refM
from cells import ROOTS
rng = random.Random(7); n = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
NEG = -F(10)**12
def rnd(a, b, m=4096): return a+(b-a)*F(rng.randrange(m+1), m)
for (chart, part), L, H, _ in ROOTS:
    L = [F(t) for t in L]; H = [F(t) for t in H]; boxes = pts = 0; sup = None; gap = None
    while boxes < n:
        p = [rnd(a, b) for a, b in zip(L, H)]
        for i in (0, 1, 3, 5):                                              # favour small values, where the divisions are delicate
            if rng.random() < .5: p[i] /= 2**rng.randrange(1, 12)
        r, s = (p[0], p[0]*p[3]) if chart == 0 else (p[0]*p[3], p[0])
        zl, zh = s+r*p[1], 1-p[1]-s
        if not zl <= zh: continue
        p[4] = rnd(zl, zh); m0 = refM(p, chart, part)
        if m0 is None: continue
        w = 2**rng.randrange(0, 10); lo = []; hi = []
        for i in range(7):
            f = (H[i]-L[i])/w/rng.choice((1, 1, 2, 8)); t = F(rng.randrange(5), 4)
            lo.append(max(L[i], p[i]-t*f)); hi.append(min(H[i], p[i]+(1-t)*f if t < 1 else p[i]))
        b = bound(tuple(lo), tuple(hi), chart, part, NEG); boxes += 1
        for q in [p]+[[rnd(a, c, 16) for a, c in zip(lo, hi)] for _ in range(12)]:
            m = refM(q, chart, part)
            if m is None: continue
            pts += 1
            if b[0] == 'I' or m > b[1]: sys.exit('VIOLATION chart %d part %d box %s %s point %s M=%s bound %s' % (chart, part, lo, hi, q, float(m), b))
            sup = m if sup is None else max(sup, m); gap = b[1]-m if gap is None else min(gap, b[1]-m)
    print('chart %d part %d: %d boxes, %d admissible points, 0 violations; largest M seen %.4f, smallest bound-M %.2e' % (chart, part, boxes, pts, sup, gap), flush=True)
