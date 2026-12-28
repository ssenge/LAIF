"""Exact point value of M, written from the formulas of proof.md (Sections 4 and 5) and sharing no code with bound.py.
M is computed twice, from S of Lemma 2 through (3) and from the explicit form (4); both must agree."""
from fractions import Fraction as F

def params(pt, chart):
    a, J, th, b, z, xi, Y = map(F, pt)
    return (a, J, th, a*b, z, xi, Y) if chart == 0 else (a*b, J, th, a, z, xi, Y)

def refM(pt, chart, part, drop=''):
    """None if the point is not admissible, else the exact maximum over the pairs of Lemma 3."""
    r, J, th, s2, z, xi, Y = params(pt, chart)
    if not (0 < r <= 1 and 0 < J < 1 and 0 <= th <= 1 and s2 >= 0 and xi >= 0): return None
    if part == 1: Y = F(3)
    e = r*J; l = 1-J; d = 1-J*(1-r); g = d+th*(1-d); h = d-(1-r)*th*l; lam = l-s2; c = z-e-s2; x = z+xi; y = Y*e
    if c < 0 or lam < z or h < 0 or x > 1-s2-e: return None
    def Phi(X): return d-h*(1-X) if X <= l else min(d, g*X)
    if drop != 'b' and Phi(x) < z: return None
    if part == 0 and drop != 'd' and Phi(s2+y) < s2+e: return None
    us = max(F(0), (y*(l-x)-s2*J)/(1-x), (z+y)*lam/(1-s2)-z); ub = min(y, lam-z)
    if us > ub: return None
    A2s = max(z, (x+e)*lam/(1-s2))
    usepi = part == 0 and y <= c
    if part == 1: pairs = [(us, A2s)]
    elif usepi: pairs = [(u, A) for u in (us, ub) for A in (A2s, max(A2s, e*lam/y))]
    else: pairs = [(us, A2s), (ub, A2s)]
    out = None
    for u, A2 in pairs:
        A1 = z+u; T1 = z+y-A1; T2 = x+e-A2
        pi = max(F(0), e*lam-y*A2)/(lam-y) if usepi else F(0)
        S = g*s2+g/lam*(A1*A2+(lam-A1)*pi)+h*T1*T2/J
        M1 = (z+s2-S-F(1, 4)+3*e/4)/e
        U = u/e; G = g*z*U/lam+h*(Y-U)*(xi/J+r)+(A2-z)/e*(g*A1/lam-h*r*(Y-U))+g*(1-A1/lam)*pi/e
        M2 = -(2*g*z-lam)**2/(4*g*lam*e)-(1-r)*th/(4*g*r)-s2*(2*g-1)**2/(4*g*e)+F(3, 4)-1/(4*g)-G
        assert M1 == M2
        out = M1 if out is None else max(out, M1)
    return out
