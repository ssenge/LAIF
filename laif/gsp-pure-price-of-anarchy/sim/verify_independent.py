"""Second verifier for the eight inequalities of PROOF.md, written from the text of PROOF.md (separately from verify.cpp).
Integer intervals (int64, unit 2^-28), outward rounding, numpy only for speed (numpy is needed); every product is checked against overflow.
usage: verify_independent.py CASE...   [--r NUM]  (NUM/1000 replaces r: test run with a wrong constant, e.g. 1200, must fail)"""
import sys, time, numpy as np
S = 28; ONE = 1 << S; BIG = 1 << 40
np.seterr(all='raise')
def chk(p, q):
    assert float(np.abs(p).max(initial=0)) * float(np.abs(q).max(initial=0)) < 9e18, 'overflow'
def fdiv(a, b):   # floor(a*2^S/b), b>0
    assert np.all(b > 0); chk(a, np.array([ONE])); return (a << S) // b
def cdiv(a, b): return -fdiv(-a, b)
class I:
    def __init__(s, lo, hi): s.lo, s.hi = lo, hi
    def __add__(s, o): o = iv(o, s); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o): return s + (-iv(o, s))
    def __rsub__(s, o): return iv(o, s) + (-s)
    def __mul__(s, o):
        o = iv(o, s); m = M = None
        for p in (s.lo, s.hi):
            for q in (o.lo, o.hi):
                chk(p, q); z = p * q
                m = z if m is None else np.minimum(m, z); M = z if M is None else np.maximum(M, z)
        return I(m >> S, -((-M) >> S))
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = iv(o, s); lo = np.minimum(fdiv(s.lo, o.lo), fdiv(s.lo, o.hi)); hi = np.maximum(cdiv(s.hi, o.lo), cdiv(s.hi, o.hi)); return I(lo, hi)
    def __rtruediv__(s, o): return iv(o, s) / s
def iv(o, like):
    if isinstance(o, I): return o
    n = np.ones_like(like.lo)
    if isinstance(o, tuple): return I(n * o[0], n * o[1])
    return I(n * int(o) * ONE, n * int(o) * ONE)
def imin(a, b): return I(np.minimum(a.lo, b.lo), np.minimum(a.hi, b.hi))
def imax(a, b): return I(np.maximum(a.lo, b.lo), np.maximum(a.hi, b.hi))
def pt(x): return I(x, x)
def isq(v, up):   # floor or ceiling of the square root, v>=0
    t = v << S; q = np.sqrt(t.astype(float)).astype(np.int64)
    for _ in range(3): q = np.where(q * q > t, q - 1, q)
    for _ in range(3): q = np.where((q + 1) * (q + 1) <= t, q + 1, q)
    assert np.all(q * q <= t) and np.all((q + 1) * (q + 1) > t)
    return np.where(q * q < t, q + 1, q) if up else q
LN2 = -((-693147181 * ONE) // 10**9)
def lnup(t):      # t>=1 (int array): halve to [1,2), then ln y <= sqrt y - 1/sqrt y at y = t^(1/16)
    t = np.maximum(t, ONE); k = np.zeros_like(t)
    while np.any(t >= 2 * ONE):
        b = t >= 2 * ONE; t = np.where(b, (t + 1) >> 1, t); k += b
    q = t
    for _ in range(5): q = isq(q, True)
    return k * LN2 + 16 * (q - fdiv(np.full_like(q, ONE), q))
def integ(w, u, A):   # upper bound of the integral of min(1, A/v) over [w, u], points
    A = np.maximum(A, 0); u = np.maximum(u, w); mid = np.clip(A, w, u); out = mid - w
    go = (u > mid) & (A > 0); m1 = np.where(go, mid, ONE); u1 = np.where(go, u, ONE)
    return out + np.where(go, (pt(A) * pt(lnup(cdiv(u1, m1)))).hi, 0)
R = None; RHO = None
def clip(z, lo, hi): return I(np.maximum(z.lo, lo), np.minimum(z.hi, hi))
class Dead:       # collects boxes excluded by the conditions; after each condition the caller may go on with safe numbers
    def __init__(s, n): s.d = np.zeros(n, bool); s.unk = np.zeros(n, bool); s.pre = None
    def pos(s, z): s.d |= z.hi <= 0            # condition z > 0
    def nneg(s, z): s.d |= z.hi < 0            # condition z >= 0
    def fix(s, z):                             # empty interval after clipping: box is dead, repair to go on
        s.d |= z.lo > z.hi; return I(np.minimum(z.lo, z.hi), z.hi)
    def den(s, z, eps):                        # denominators that may touch 0: not decided, box is split
        s.pre = s.d.copy()                     # later conditions use the raised denominator, so they may not exclude an undecided box
        s.unk |= z.lo < eps; return I(np.maximum(z.lo, eps), np.maximum(z.hi, eps))
def case_A0(z, k):
    a, b = z; k.nneg(a + b - 1); X = b * (1 - a); sp = (1 - b) / ((1 - X) * (iv(R, a) - b)); k.nneg(sp - 1)
    return (1 + a * sp * b - iv(R, a) * (a + b)).hi
def case_C(z, k, one):
    a, b, c, u = z; r = iv(R, a); e0 = a + b - 1; k.nneg(e0); e = k.fix(clip(e0, 0, BIG)) / a
    k.pos(a - r * c); k.nneg(u - b); k.nneg(b - u * (1 - c)); q = c / a; k.nneg((1 - a) * b + a * e - u * (1 - q))
    u = k.fix(clip(u, b.lo, BIG)); s = r * (a + b)
    if one: return (1 + a * u + c * b + c * e * pt(lnup(cdiv(u.hi, b.lo))) - r * c * u - s).hi
    A = a; d = u - e; ok = d.lo > ONE // 512; d1 = I(np.where(ok, d.lo, ONE), np.where(ok, d.hi, ONE)); q = c * u / d1
    A = I(A.lo, np.where(ok, np.minimum(A.hi, q.hi), A.hi)); t = (1 - r * b) / (1 - b); A = I(np.minimum(A.lo, t.lo), np.minimum(A.hi, t.hi)); k.d |= A.hi < 0
    A = I(np.minimum(A.lo, A.hi), A.hi)
    return np.minimum((1 + a * u + b * A - r * c * u - s).hi, (1 + a * u - c * (u - b) - s).hi)
def Fup(a, e, s, w):  # F(al,be,x,w), be = 1-al+al e: multilinear in e,s,w, concave in al
    m = (a.lo + a.hi) >> 1; M = pt(m); d = I(a.lo - m, a.hi - m); best = None; r = iv(R, a)
    for E in (e.lo, e.hi):
        for T in (s.lo, s.hi):
            for V in (w.lo, w.hi):
                E1, T1, V1 = pt(E), pt(T), pt(V); g = T1 * (1 - 2 * M * (1 - E1)) + V1 - r * (E1 + V1 * T1)
                f = (1 + T1 * (M - M * M * (1 - E1)) + M * V1 - r * (1 + M * E1 + M * V1 * T1) + g * d).hi
                best = f if best is None else np.maximum(best, f)
    return best
def common(z, k):
    a, e, x, w = z[:4]; r = iv(R, a); b = 1 - a + a * e; k.pos(1 - r * b); b = k.fix(clip(b, 0, (1 / r).hi)); X = b * (1 - a); k.nneg(X - x); x = k.fix(clip(x, 0, X.hi))
    k.nneg(w - x); k.nneg(b - w); w = k.fix(clip(w, x.lo, b.hi)); s = 1 / (1 - x); wx = w * x; h = wx / (1 - wx)
    return a, b, e, x, w, s, wx, h, X, r, 1 - (1 + h) / r, 1 + a * e, x * w + (1 - x) * e
def G1(k, w, x, e, y, wx, h, D0):
    rho = iv(RHO, w); easy = D0.lo < ONE // 128; D = I(np.where(easy, ONE // 128, D0.lo), np.where(easy, ONE // 128, D0.hi)); hw = (h * w).hi
    phi = y / (1 - y)
    def cond(p): p = I(np.maximum(p.lo, 0), np.maximum(p.hi, 0)); return (p.lo <= e.hi) & ((x + (1 - x) * p).lo <= w.hi)
    g = np.where(cond((D - wx) * w), hw, -BIG)
    g = np.maximum(g, np.where((w - y - rho).hi >= 0, (h * (w - rho - y) + phi * rho).hi, -BIG))
    kap = (1 - D) / D; V = imax(y, rho - (kap - 1) * y + kap * y * y); V = pt(V.lo)   # falls in VT
    g = np.maximum(g, np.where(cond(y * (D - y) / (1 - y)) & (V.lo <= w.hi), (h * (w - V) + phi * (V - y)).hi, -BIG))
    return np.where(easy, hw, g)
def total(F, a, Y): return np.where(Y <= -BIG, -BIG, F + np.where(Y > 0, (pt(np.maximum(Y, 0)) * pt(a.hi)).hi, 0))
def case_J(z, k, one):
    a, b, e, x, w, s, wx, h, X, r, D0, ab, G = common(z, k); F = Fup(a, e, s, w); s3 = imin(s, 1 + h); s2 = 1 / (1 - X)
    T = imax(imax(I(isq(np.maximum(x.lo, 0), False), isq(x.hi, True)), x / X), w); k.nneg(b - T); y = z[4]
    def L(K): return np.minimum((b * (1 - s2 / r) + K / r).lo, (1 - s2 / r + K / r).lo)
    if one:
        k.nneg(wx - y); y = k.fix(clip(y, 0, wx.hi)); E = (1 + a * s * b - a * (s - s3) * T - r * ab).hi; K = (s2 - s) * b + (s - s3) * T
        Y = np.maximum(0, (h * (w - x / X)).hi); Y = np.maximum(Y, np.where(L(K) <= (wx * w + e).hi, (h * w).hi, 0)); Y = np.maximum(Y, G1(k, w, x, e, y, wx, h, D0))
        return np.minimum(E, total(F, a, Y))
    u = y; k.nneg(u - w); k.nneg(b - u); u = k.fix(clip(u, w.lo, b.hi)); T = imax(T, u)
    E = (1 + a * s * b - a * (s - s3) * T - a * (s3 - 1) * u - r * ab).hi; K = (s2 - s) * b + (s - s3) * T + (s3 - 1) * u
    k.d |= ((G - D0 * w).hi < 0) & (L(K) > G.hi); Y = integ(w.lo, u.hi, G.hi); alt = (G * (u - w) / b).hi
    return np.minimum(E, total(F, a, np.where((G - D0 * w).hi < 0, np.minimum(Y, np.maximum(alt, 0)), Y)))
def two(z, k, b1):
    q = common(z, k); a, b, e, x, w, s, wx, h, X, r, D0, ab, G = q; s3 = imin(s, 1 + h) if b1 else iv(1, a)
    k.nneg(1 - a * s); k.pos(1 - a * s * (1 - b) - r * b); k.pos(1 - (1 - a * s) * b - a * (s - s3) * w - r * a); k.pos(1 + a * s * b - a * (s - s3) * w - r * ab)
    return q
def case_B1(z, k):
    a, b, e, x, w, s, wx, h, X, r, D0, ab, G = two(z, k, True); y = z[4]; k.nneg(wx - y); y = k.fix(clip(y, 0, wx.hi)); k.pos(x * (b - w) - iv(RHO, a) * w)
    return total(Fup(a, e, s, w), a, G1(k, w, x, e, y, wx, h, D0))
def case_B2(z, k, one):
    a, b, e, x, w, s, wx, h, X, r, D0, ab, G = two(z, k, False); rho = iv(RHO, a); D = z[4]; k.pos(D - D0); D = k.fix(clip(D, D0.lo, BIG)); D = k.den(D, ONE // 32)
    v = imin(w * (1 + x * (1 - D) / D), G / D); k.nneg(v - w); u = np.minimum(v.hi, b.hi); k.d |= u < w.lo; k.pos(x * b + (1 - x) * pt(u) - r * w)
    F = Fup(a, e, s, w); V = pt(v.hi); du = pt(np.maximum(u - w.lo, 0))
    if one:
        M = ((r * D - rho) * V + h * (V - w)).hi; k.d |= M < 0; M = np.maximum(M, 0); pos = w.lo > ONE // 512
        M = np.where(pos, np.minimum(D.hi, cdiv(M, np.where(pos, w.lo, ONE))), D.hi); return total(F, a, (pt(M) * du).hi)
    N = h + r * D - rho; k.nneg(N); vf = np.minimum(u, (V * I(np.maximum(N.lo, 0), np.maximum(N.hi, 0)) / (h + D)).hi); k.d |= vf < w.lo
    t = np.maximum(w.lo, np.minimum(vf, (G / D).hi)); Y = (D * du).hi + np.maximum(0, integ(w.lo, t, G.hi) - (pt(D.lo) * pt(t - w.lo)).lo)
    return total(F, a, Y)
q = lambda n, d: (n * ONE // d, -(-n * ONE // d)); ab = q(1, 5)[0], q(4, 5)[1]; J = [ab, (0, ONE), (0, q(64, 100)[1]), (0, ab[1])]
CASES = {'A0': (case_A0, [ab, ab]), 'C1': (lambda z, k: case_C(z, k, True), [ab, ab, (0, ab[1]), (0, ONE)]), 'C2': (lambda z, k: case_C(z, k, False), [ab, ab, (0, ab[1]), (0, ONE)]),
  'J1': (lambda z, k: case_J(z, k, True), J + [(0, q(52, 100)[1])]), 'J2': (lambda z, k: case_J(z, k, False), J + [(0, ONE)]), 'B1': (case_B1, J + [(0, q(52, 100)[1])]),
  'B2a': (lambda z, k: case_B2(z, k, True), J + [(0, ONE)]), 'B2b': (lambda z, k: case_B2(z, k, False), J + [(0, ONE)])}
def run(name, CH=60000, limit=60_000_000):
    f, dom = CASES[name]; lo = np.array([[d[0] for d in dom]], np.int64); hi = np.array([[d[1] for d in dom]], np.int64); w0 = (hi - lo)[0].astype(float)
    stack = [(lo, hi)]; n = 0; t0 = time.time(); small = 1.0
    while stack:
        lo, hi = stack.pop()
        if len(lo) > CH: stack.append((lo[CH:], hi[CH:])); lo, hi = lo[:CH], hi[:CH]
        n += len(lo); k = Dead(len(lo)); ub = f([I(lo[:, i].copy(), hi[:, i].copy()) for i in range(len(dom))], k)
        if k.pre is not None: k.d = np.where(k.unk, k.pre, k.d)
        bad = ~(k.d | ((ub < 0) & ~k.unk)); lo, hi = lo[bad], hi[bad]
        if not len(lo): continue
        rel = (hi - lo) / w0; j = rel.argmax(1); i = np.arange(len(lo)); small = min(small, rel.max(1).min())
        if (hi - lo)[i, j].min() <= 64 or n > limit:
            p = (hi - lo)[i, j].argmin(); print(name, 'NOT PROVED boxes', n, 'open box', lo[p] / ONE, hi[p] / ONE, 'bound', ub[bad][p] / ONE, flush=True); return False
        m = (lo[i, j] + hi[i, j]) >> 1; h1 = hi.copy(); h1[i, j] = m; l2 = lo.copy(); l2[i, j] = m
        stack.append((np.concatenate([lo, l2]), np.concatenate([h1, hi])))
    print(f'{name} PROVED boxes {n} smallest split width {small:.1e} time {time.time()-t0:.1f}s', flush=True); return True
if __name__ == '__main__':
    a = sys.argv[1:]; R = (12591334158 * ONE // 10**10, -(-12591334159 * ONE // 10**10))
    if '--r' in a: i = a.index('--r'); R = q(int(a[i + 1]), 1000); del a[i:i + 2]
    RHO = (R[0] - ONE, R[1] - ONE); assert LN2 / ONE > np.log(2) and lnup(np.array([5 * ONE]))[0] / ONE > np.log(5)
    sys.exit(0 if all([run(c) for c in (a or CASES)]) else 1)
