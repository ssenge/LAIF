"""Interval-arithmetic certificate for the numerical constants in PROOF.md (Lemma 4, Theorems 6 and 7).

Needs mpmath. Every printed bound is an outward-rounded enclosure; every check is an assert.
The roots found by bisection are unique by the monotonicity shown in PROOF.md.
The monotonicity in M that extends the values at one M to a range of M is proved in PROOF.md, not here.
"""
from mpmath import iv, mpf

iv.dps = 30
pi = iv.pi
P4 = pi**2 / 4
I = iv.mpf

def cosh(x): return (iv.exp(x) + iv.exp(-x)) / 2
def sinh(x): return (iv.exp(x) - iv.exp(-x)) / 2
def tanh(x): return sinh(x) / cosh(x)
def kappa(k): return iv.sqrt(1 - k * k)

def R(M):
    """The function R(M) of Theorem 6, all integrals in closed form."""
    m, kp, km = iv.sqrt(M), iv.sqrt(P4 + M), iv.sqrt(P4 - M)
    s_plus = (1 + iv.sin(2 * m) / (2 * m)) / 2 / iv.cos(m)**2
    s_minus = (1 + sinh(2 * m) / (2 * m)) / 2 / cosh(m)**2
    J = lambda k: (1 - iv.sin(2 * k) / (2 * k)) / (2 * k * k)   # integral of (sin(kx)/k)^2 over [0,1]
    return s_plus / s_minus * (J(km) / J(kp)) * (P4 + M) / (P4 - M)

def bracket(f, a, b, steps=70):
    """Points a < b with certified f(a) < 0 < f(b), narrowed by bisection."""
    a, b = mpf(a), mpf(b)
    assert f(I(a)).b < 0 < f(I(b)).a
    for _ in range(steps):
        c = (a + b) / 2
        v = f(I(c))
        if v.b < 0: a = c
        elif v.a > 0: b = c
        else: break
    return a, b

def theorem6():
    for n, low in ((3, '0.53516'), (4, '0.82852'), (5, '1.02240'), (10, '1.49043')):
        a, b = bracket(lambda M: R(M) - (n - 1)**2, '0.2', '1.8', 45)
        assert R(I(low)).b < (n - 1)**2
        print('Theorem 6: n =', n, ' M0(n) in', (a, b), ' >=', low)
    assert R(I('0.5')).b < 4
    print('Theorem 6: R(1/2) =', R(I('0.5')))

def lemma4():
    M = I('0.4')
    m, kp, km = iv.sqrt(M), iv.sqrt(P4 + M), iv.sqrt(P4 - M)
    Q = cosh(m)**2 * (1 + iv.sin(2 * km) / (2 * km)) / 2
    t = bracket(lambda x: Q - iv.cos(x)**2, '0.0001', '1.57')[0]    # lower bound of arccos(sqrt(Q))
    margin = (P4 - M) * I(t) / kp / cosh(m) - M * pi**2 / (pi**2 - M)
    assert margin.a > mpf('0.05889')
    print('Lemma 4: margin at M = 0.4 >=', margin.a)

def theorem7():
    s, t = iv.sqrt(I(30)), I('2.2')                                 # all k below are in units of sqrt(M)
    d1 = bracket(lambda k: k * iv.sin(pi * k) * tanh(kappa(k) * (s - pi)) - kappa(k) * iv.cos(pi * k), '0.05', '0.49')
    well = (1 - I(d1[1])**2).a
    N = bracket(lambda k: k * iv.sin(t * k) - kappa(k) * tanh(kappa(k) * (s - t)) * iv.cos(t * k), '0.05', '0.7')
    small = (1 + pi**2 / 120 - I(N[0])**2).b
    h = bracket(lambda k: -(k * iv.cos(t * k) + kappa(k) * iv.sin(t * k)), '0.72', '0.99999')
    large = (I(h[1])**2).b
    assert well > mpf('0.8562') and small < mpf('0.8486') and large < mpf('0.8267')
    print('Theorem 7, M = 30: gap/M of the leaf well >=', well)
    print('Theorem 7, M = 30: radial step, theta <= 2.2: <=', small, '; theta >= 2.2: <=', large)

if __name__ == '__main__':
    theorem6(); lemma4(); theorem7()
    print('all assertions hold')
