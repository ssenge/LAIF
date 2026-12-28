"""Support for CLOSE.md (Theorem C: the best ratio is > 5).
Part 1 (rigorous, interval arithmetic): lambda1 is a root of 2^l (2-l) = 2 inside a small disc; the exponents 2 lambda1 and 2 Re lambda1 are no roots; gain G0 > 0.
Part 2 (floating point, illustration only): margins of (F1)-(F3) for concrete eps on a grid.
All mode functions are finite sums  sum c_i t^{e_i}  with t = 1 + nu*pb/(1-pb)."""
import math
from mpmath import iv, mp, mpf, mpc, findroot
iv.dps = 40; mp.dps = 40

class I:  # complex interval (rectangle)
    def __init__(s, re, im=0): s.re = iv.mpf(re); s.im = iv.mpf(im)
    def _c(o): return o if isinstance(o, I) else I(o)
    def __add__(s, o): o = I._c(o); return I(s.re+o.re, s.im+o.im)
    __radd__ = __add__
    def __neg__(s): return I(-s.re, -s.im)
    def __sub__(s, o): return s + (-I._c(o))
    def __rsub__(s, o): return I._c(o) - s
    def __mul__(s, o): o = I._c(o); return I(s.re*o.re - s.im*o.im, s.re*o.im + s.im*o.re)
    __rmul__ = __mul__
    def inv(s): d = s.re*s.re + s.im*s.im; assert d.a > 0; return I(s.re/d, -s.im/d)
    def __truediv__(s, o): return s * I._c(o).inv()
    def __rtruediv__(s, o): return I._c(o) * s.inv()
    def conjugate(s): return I(s.re, -s.im)
    def abs2(s): return s.re*s.re + s.im*s.im

def powT(T, e):
    """T^e for real T > 0."""
    if isinstance(e, I):
        L = iv.log(iv.mpf(T)); r = iv.exp(L*e.re); return I(r*iv.cos(L*e.im), r*iv.sin(L*e.im))
    return complex(T)**e

def ev(f, T): return sum((c*powT(T, e) for c, e in f), 0*f[0][0])
def conj(f): return [(c.conjugate(), e.conjugate()) for c, e in f]

def modes(lam, s, C, tau=0.0, a=None):
    """omega, alpha, beta, k1, k2 for base rate pb = 1/2 + s; lam = 2 mu. C = number constructor."""
    pb = C(0.5) + C(s); a = a if a is not None else 1 + (1 - C(s)*C(s))/(2*pb)
    q = (1 - pb)/pb                     # nu = q (t-1)
    e_ = 6 - 2*a                        # 1 + c - 2a with c = 5
    TT = 1/(1 - pb); mu = lam/2
    def solve(kap, src):                # pb t f' + (kap - 2 pb) f + src = 0, f(1) = 0
        f = [(-c/(pb*e + kap - 2*pb), e) for c, e in src]
        f.append((-sum((c for c, _ in f), C(0)), (2*pb - kap)/pb)); return f
    nu = [(q, C(1)), (-q, C(0))]
    def T(f): return [(c*e - 2*c, e) for c, e in f] + [(-TT*c*e, e - 1) for c, e in f]
    char = lambda kap, f: (kap - 2*pb)*ev(f, tt) - 2*(a - 1)
    tt = 2 if isinstance(pb, I) else (1/(1 - pb)).real
    sc = lambda k, f: [(k*c, e) for c, e in f]
    w = solve(mu, sc(e_, nu)); h = C(0.5)
    f1 = solve(2*mu, sc(e_, nu)); a0 = solve(2*mu, sc(h, T(w)))
    k1 = (ev(w, tt) - (2*mu - 2*pb)*ev(a0, tt))/char(2*mu, f1)
    al = a0 + sc(k1, f1)
    m0 = mu + mu.conjugate(); src = sc(C(0.25), T(w) + conj(T(w)))
    f2 = solve(m0, sc(e_, nu)); b0 = solve(m0, src + sc(-C(tau), nu))
    k2 = (C(tau) + h*(ev(w, tt) + ev(conj(w), tt)) - (m0 - 2*pb)*ev(b0, tt))/char(m0, f2)
    be = b0 + sc(k2, f2)
    return dict(pb=pb, a=a, w=w, al=al, be=be, k1=k1, k2=k2, tt=tt, solve=solve, nu=nu, char=char, sc=sc, mu=mu,
                chars=(char(mu, w), char(2*mu, f1), char(m0, f2)))

def G0parts(m, C):  # f(1) + 8 int_1^2 f t^-3 dt at pb = 1/2
    def J(f): return ev(f, 2) + 8*sum((c*(powT(2, e - 2) - 1)/(e - 2) for c, e in f), C(0))
    return J(m['al']), J(m['be'])

def part1():
    l0 = findroot(lambda l: 2**l*(2-l) - 2, mpc(-2.545, 10.754)); r = mpf(10)**-25
    F = lambda l: powT(2, l)*(2 - l) - 2
    dF = lambda l: powT(2, l)*((2 - l)*iv.log(iv.mpf(2)) - 1)
    c = I(l0.real, l0.imag); X = I(iv.mpf([l0.real - r, l0.real + r]), iv.mpf([l0.imag - r, l0.imag + r]))
    # interval Newton: N(X) = c - F(c)/F'(X) inside X  => exactly one root in X
    N = c - F(c)/dF(X)
    assert N.re.a > X.re.a and N.re.b < X.re.b and N.im.a > X.im.a and N.im.b < X.im.b
    m = modes(X, 0, I); g1, g2 = G0parts(m, I)
    G = iv.sqrt(g1.abs2()) + g2.re
    assert m['chars'][1].abs2().a > 0 and m['chars'][2].abs2().a > 0
    print('lambda1 in', X.re, X.im); print('G0 in', G); assert G.a > 0.0127
    return complex(l0), g1

def part2(l0, eps, smax=0.03, ns=5, tau=0.0005, M=3.0, delta=0.0):
    import numpy as np, cmath
    C = complex; m = modes(l0, 0.0, C); g1, g2 = G0parts(m, C); b0 = cmath.exp(-0.5j*cmath.phase(g1))
    nus = np.linspace(0, 1, 41); worst = {}
    for s in np.linspace(-smax, smax, ns):
        pb0 = 0.5 + s
        # root lambda(s) of the characteristic equation, secant iteration
        def ch(l): return modes(l, s, C)['chars'][0]
        x0, x1 = l0, l0 + 1e-4; f0, f1 = ch(x0), ch(x1)
        for _ in range(30):
            if abs(f1) < 1e-13 or x1 == x0: break
            x0, x1, f0 = x1, x1 - f1*(x1 - x0)/(f1 - f0), f1; f1 = ch(x1)
        m = modes(x1, s, C, tau); pb = pb0; a = m['a'].real; mu = m['mu']; tt = m['tt']; q = (1 - pb)/pb
        t = 1 + nus/q; dt = 1/q
        E = lambda f, d=0: sum((c*(e if d else 1)*(dt if d else 1)*np.exp((e - d)*np.log(t)) for c, e in f), 0)
        W, W1, A, A1 = E(m['w']), E(m['w'], 1), E(m['al']), E(m['al'], 1)
        B, B1 = E(m['be']).real, E(m['be'], 1).real
        Nf = m['sc'](b0*b0, m['al']) + m['be']     # real part = N_{b0}
        th = 5*(1 - pb) + 0.1
        def gam(g):
            f = m['solve'](C(0), Nf + m['sc'](C(-g), m['nu'])); return f
        # largest g with N(1) - 2 pb gamma(1) >= g  (linear in g)
        G = lambda g: (ev(Nf, tt) - 2*pb*ev(gam(g), tt)).real - g
        g = G(0)/(G(0) - G(1)); gf = gam(g); Ga, Ga1 = E(gf).real, E(gf, 1).real; Nn = E(Nf).real
        for rad in np.linspace(0, M + 0.5, 8):
            for ph in np.linspace(0, 2*np.pi, 12, endpoint=False):
                x = eps*rad*np.exp(1j*ph); on = rad <= M
                p = pb + x.real + (m['k1']*x*x).real + m['k2'].real*abs(x)**2
                P = a*nus**2 - nus + (x*W).real + (x*x*A).real + abs(x)**2*B + eps**2*Ga
                P1 = 2*a*nus - 1 + (x*W1).real + (x*x*A1).real + abs(x)**2*B1 + eps**2*Ga1
                LP = (mu*x*W).real + (2*mu*x*x*A).real + 2*mu.real*abs(x)**2*B + (eps**2*Nn if on else 0)
                FI = nus*P1 - 2*P; c = 5 + delta
                R = (1 - p)*(1 - c*nus + P1) + p*FI + LP; Wt = p*FI + LP; H = 1 + p*(FI - P1 - th*(1 - nus)) + LP
                for k, v in (('R/nu', (R[1:]/nus[1:]).min()), ('W/nu', (Wt[1:]/nus[1:]).min()), ('H', H.min()), ('H(1)', H[-1]), ('g', g), ('R(0)', -abs(R[0]))):
                    if v < worst.get(k, (9,))[0]: worst[k] = (float(v), round(float(s), 3), round(rad, 2), round(ph, 2))
    print('eps', eps, 'delta', delta, {k: v for k, v in worst.items()})

if __name__ == '__main__':
    l0, _ = part1()
    for eps, d in ((1e-6, 0.), (1e-6, 1e-14)): part2(l0, eps, tau=0.001, M=40.0, delta=d)
