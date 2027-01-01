"""Total variation at the top of the gadget spine of pinssm.py, far end pinned in or out: it decays like 2/distance."""
from fractions import Fraction as F
def comb(ch):
    A = B1 = B2 = 1
    for a, b, c in ch: A *= b+c; B1 *= a+b; B2 *= b
    return (A, B1-B2, B2)
def gadget(h):
    g = (F(0), F(1), F(1)); size = 3          # pinned-out root over a path of two vertices
    for _ in range(h):
        d = comb([g, g]); c = comb([d, d]); g = comb([c, c]); g = (F(0), g[1], g[2]); size = 8*size+7
    return tuple(float(x) for x in g), size
def marg(g, l, bottom):
    m = bottom                                   # vector of v_l after its pin (v_l also carries a gadget)
    m = comb([g]); m = (m[0], 0.0, 0.0) if bottom == 'in' else (0.0, m[1], m[2])
    for _ in range(l):
        m = comb([g, m]); s = sum(m); m = tuple(x/s for x in m)
    A, B, C = m; return A/(A+B)                  # v0 unpinned root, must be dominated
for h in (2, 3):
    g, size = gadget(h); R = 1 + g[2]/g[1]
    print('h=%d gadget size %d, R=%.3g, sqrtR=%.3g' % (h, size, R, R**.5))
    for l in (10, 11, 100, 101, 1000, 1001, 10000, 100000):
        tv = abs(marg(g, l, 'in') - marg(g, l, 'out'))
        print('   dist %6d: TV at v0 = %.4f' % (l, tv))
        if h == 3: assert 1.5 < tv*l < 2.5   # TV ~ 2/dist: polynomial, not exponential, decay
