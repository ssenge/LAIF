"""Rational bounds for the scalar inequalities in PROOF_GAP.md."""
import ast
from fractions import Fraction
from math import factorial
from pathlib import Path

if not __debug__:
    raise AssertionError("Assertions must be enabled")

# All divisions go through Fraction. Disallow inexact numeric literals even
# in intermediate expressions and guard the rational constructor at runtime.
for node in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8"))):
    if isinstance(node, ast.Constant):
        assert not isinstance(node.value, (float, complex)), node.lineno
    assert not isinstance(node, ast.Div), "Use r(n, d) for division"
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        assert node.func.id not in ("float", "complex")
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
        assert isinstance(node.right, ast.Constant) and type(node.right.value) is int
        assert node.right.value >= 0


def r(n, d=1):
    assert type(n) in (str, int, Fraction) and type(d) in (int, Fraction)
    return Fraction(Fraction(n), d)


def ipow(base, exponent):
    assert type(base) in (int, Fraction) and type(exponent) is int and exponent >= 0
    return pow(base, exponent)


def atan_bounds(x):
    assert 0 < x < 1
    term = x
    total = 0
    for j in range(24):
        total += r(term, 2*j+1)
        term *= -x*x
    return total, total + r(term, 49)


def exp_bounds(x):
    # Positive Taylor sum through degree 48 and a geometric majorant.
    assert 0 < x < 50
    term = total = r(1)
    for j in range(1, 49):
        term *= r(x, j)
        total += term
    return total, total + r(term*x, 49*(1-r(x, 50)))


# S1. Constants and Gaussian moments.
q, T, L, b, lam = map(r, (".234", ".078", "3.4", ".4", "1.1"))
assert q == 3*T and 0 < T < b < 1 and L > 3
assert r(".056")*T**3 == r(".000026574912")
assert r(".056", 4) == r(".014")
a1, a2 = atan_bounds(r(1, 2))
a3, a4 = atan_bounds(r(1, 3))
pi_lo, pi_hi = 4*(a1+a3), 4*(a2+a4)
lo, hi = r(".79788"), r(".79789")
assert 0 < lo < hi < 1 and 0 < pi_lo < pi_hi
assert r(1, 2) * r(1, 3) < 1
assert r(1, 2) + r(1, 3) == 1 - r(1, 2) * r(1, 3)
assert lo**2*pi_hi < 2 < hi**2*pi_lo
dl, du = 1-hi**2, 1-lo**2
mom = [1, lo]
for j in range(2, 9):
    mom.append((j-1)*mom[-2])
assert mom[2:7] == [1, 2*lo, 3, 8*lo, 15] and mom[8] == 105

# S2. Integrals of the compactly supported test.
p = r(2, 3*L)
assert 0 < p < 1-p < 1


def J(j, power):
    # Integral of y^j (1-y/2)_+^power.
    return r((ipow(2, j+1))*factorial(j)*factorial(power), factorial(j+power+1))


def I(j):
    return J(j, 2) - r(p*(ipow(L, j+1)), j+1)


def V(j):
    return J(j, 4) - 2*p*J(j, 2) + r(p*p*(ipow(L, j+1)), j+1)


mass = r(".8")
assert I(0) == 0 and I(1) == -mass and I(2) < 0
assert V(0) == r(2, 5)-r(4, 9*L) and 0 < V(2) < r(".476")
series = sum(r((ipow(-1, j))*I(2*j+2), (ipow(2, j))*factorial(j)*(2*j+1)*(2*j+2))
             for j in range(40))
error = r(hi*L**83, (2**40)*factorial(40)*81*82)
Alo, Ahi = r(".19823"), r(".19825")
assert series < 0 and Alo < mass + hi*series - error
assert mass + lo*series + error < Ahi
root = r("1.00304")
assert root > 1 and 1+T*T < root**2
beta = root*(mass-Alo)
alpha, nu = r(".15669"), r(".217")
assert r(".6") < mass-Ahi < beta < r(".605") < mass
assert 0 < Alo < Ahi < mass and lo*(mass-beta) > alpha > 0

# S3. Derivative envelope, exponential chord and test norm.
z = (L*T)**2
assert exp_bounds(r(9, 2))[1] < 1+r(9, z)
assert lo*L > r(z, 9)*exp_bounds(r(L*L, 2))[1]
assert exp_bounds(r(z, 2))[1] < 1+r(".52")*z
assert hi*(V(0)+r(".52")*T*T*r(".476"))+2*r(".605")**2*T**3 < nu
assert alpha**2 > 2*nu*r(".056")

# S4. Half-normal projection and triangle.
u = r(2, 3)
assert 2*lam == r("2.2") and lam*lam == r("1.21") and lam*b < 1
assert r(3, 10) == r(".3") and 0 < 1-r(".3")*b*b and 0 < 1-r(b*b, 4)
assert u*b < lo and 1-hi*(1+u)*b > 0
assert hi < 2*lam*dl
assert lam*lam*b < u*lo*(1-r(".3")*b*b)
assert r(1, 4)-r(b*b, 24) > r(".24")
assert 0 < 1-r(".24")*b*b and 1-2*u*hi*b > 0
assert 2*u*r(".3") == r(".4")
assert r(".24")*(2-r(".24")*b*b)*(1-2*u*hi*b) > r(".4")*hi*b

# S5. Norm, tail, signed second moment.
C, D = r("2.629"), r("4.5")
assert r(3*hi**2, 2*dl) < C
assert r(16*lo**4, 3*du) > r("5.94")
assert r(15, 2)*(r(hi*hi*u*u, dl)+r(hi*(2*lam)**3, 6)) < r("16.47")
a = r(b, T)
assert a > 5 and a*a > 4
tail = r(2*hi**2*(a*a+2), 3*T*T*exp_bounds(r(a*a, 2))[0])
assert tail < r(".011")
assert r("5.94")-r("16.47")*T-r(".011") > D
assert r(lo*(u*b-lo)*(1-r(b*b, 4)), du)+lam*lam*b*b < -r(".9")
assert r(hi**3*(1+lam*lam*b*b), 2*dl) < r(".84") and r(hi, 2) < r(".84")
assert 3*r(T, b)**2 < r(".12")
assert r(3*T*T, 2) < r(".9")*(1-r(".12"))

# S6. Projections in two different coordinates.
mu, v, w = r(".1591"), r(".2788"), r("1.115")
assert r(15, 2) == r("7.5") and r(3, 4) == r(".75")
assert r(lo**2, 4) > mu and 3-r("7.5")*T*T > 0
assert r(lo**4, 4*du) > v and r(lo**4, du) > w
N2 = r(15*hi**2*T*T, 9)
assert r(3*hi**2, 4)+N2 < r(".486")
assert r(105*hi**2*T**4, 64)+N2 < r(".086")**2
assert C-mu*(3-r("7.5")*T*T) < r("1.48")**2
assert 1-r(4*T, 3)-r(".75")*T*T > 0 and 1-T-T*T > 0
assert C-3*mu-v-w < r(".76")
assert -D+r("7.5")*mu*T+2*v*(r(4, 3)+r(".75")*T)+2*w*(1+T) < 0
pair = r("1.51")
assert r(".486")+r(".76")+2*r(".086")*r("1.48") < pair

# S7. Dependence on k.
rho = r(".414")
assert C > C-pair > 2*D*T > 0 and 2*D == 9
assert (C+2*pair-D*T)*T < rho

# S8. Pairings and final comparison.
assert r(T*abs(I(2)), 2)*(1+T*T)*root < r(".6") and hi < 1
assert r(3*r(".011"), 4*a) < r(".002")
cost = r("1.7")
assert r(".605")*r(".84")+hi*(1-p)*lam*lam*r(3, 2)+r(".002") < cost
assert 2*alpha-cost*T*T > 0 and (2*alpha-cost*T*T)**2 > rho*nu > 0
print("S1 through S8 passed")
