"""Finite rational inequality checks for PROOF_ANGLE.md, Section 7, and PROOF_LENGTHS.md, Sections 2 and 5. Run with assertions enabled."""
from math import factorial
from functools import lru_cache

S = 10**48


class Box:
    __slots__ = ('a', 'b')

    def __init__(self, a, b):
        self.a, self.b = a, b

    def __repr__(self):
        return f"[{self.a/S:.9g},{self.b/S:.9g}]"

    def __add__(x, y):
        if type(y) is int:
            return Box(x.a+y*S, x.b+y*S)
        return Box(x.a+y.a, x.b+y.b)

    __radd__ = __add__

    def __neg__(x):
        return Box(-x.b, -x.a)

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return -x + y

    def __mul__(x, y):
        if type(y) is int:
            return Box(x.a*y, x.b*y) if y >= 0 else Box(x.b*y, x.a*y)
        if x.a >= 0 and y.a >= 0:
            return Box(x.a*y.a//S, -(-x.b*y.b//S))
        p, q, r, s = x.a*y.a, x.a*y.b, x.b*y.a, x.b*y.b
        return Box(min(p,q,r,s)//S, -(-max(p,q,r,s)//S))

    __rmul__ = __mul__

    def __truediv__(x, y):
        if type(y) is int:
            assert y > 0
            return Box(x.a//y, -(-x.b//y))
        assert y.a > 0
        return x * Box(S*S//y.b, -(-S*S//y.a))

    def __rtruediv__(x, y):
        return Box(y*S, y*S)/x

    def split(x):
        c = (x.a+x.b)//2
        assert x.a < c < x.b
        return Box(x.a,c), Box(c,x.b)


one = Box(S,S)
pi = Box(3141592653589793238*10**30,3141592653589793239*10**30)


# Check the pi enclosure with more precision than Box arithmetic.
from fractions import Fraction


def atan_bounds(n):
    a = sum(Fraction((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(16))
    return a, a+Fraction(1,33*n**33)


lo, hi = atan_bounds(5)
ll, hh = atan_bounds(239)
assert pi.a < S*(16*lo-4*hh) < S*(16*hi-4*ll) < pi.b

# cos, sinc, (1-sinc)/x^2, (sinc-cos)/x^2
def coeff(i, j):
    return (-1)**i * ((2*i+2 if j == 3 else 1)*one/factorial(2*i+[0,1,3,3][j]))


C = [[coeff(i,j) for i in range(33)] for j in range(4)]
assert 70*4**66*S < factorial(66)


def poly(x, j, derivative=False):
    xx = x*x
    v = Box(0,0)
    for i in range(32, 0 if derivative else -1, -1):
        v = v*xx + (2*i if derivative else 1)*C[j][i]
    return (v*x if derivative else v) + Box(-1,1)


@lru_cache(maxsize=16384)
def at(a, j):
    return poly(Box(a,a),j)


class Jet:
    # Derivative in one specified direction
    def __init__(self, x, d):
        self.x, self.d = x, d

    def __add__(x,y):
        if type(y) is Jet:
            return Jet(x.x+y.x,x.d+y.d)
        return Jet(x.x+y,x.d)

    __radd__ = __add__

    def __neg__(x):
        return Jet(-x.x,-x.d)

    def __sub__(x,y):
        return x+(-y)

    def __rsub__(x,y):
        return -x+y

    def __mul__(x,y):
        if type(y) is Jet:
            return Jet(x.x*y.x,x.d*y.x+x.x*y.d)
        return Jet(x.x*y,x.d*y)

    __rmul__ = __mul__

    def __truediv__(x,y):
        if type(y) is Jet:
            r = x.x/y.x
            return Jet(r,(x.d-r*y.d)/y.x)
        return Jet(x.x/y,x.d/y)

    def __rtruediv__(x,y):
        return Jet(y*one,0*one)/x


def fun(x,j=1):
    if type(x) is Jet:
        return Jet(fun(x.x,j),poly(x.x,j,True)*x.d)
    assert 0 <= x.a <= x.b <= 4*S
    return Box(-S if j == 0 and x.b >= pi.a else at(x.b,j).a,at(x.a,j).b)


def sin(x):
    return x*fun(x)


def I(x):
    return fun(x,3)/fun(x)


def equations(h,v,w):
    p = pi if type(h) is Box else Jet(pi,0*one)
    l = p-h
    if type(l) is Jet:
        l.x = Box(max(l.x.a,0),l.x.b)
    else:
        l = Box(max(l.a,0),l.b)
    z = h*h*v
    k = l*w
    c = k*z
    if type(h) is Box and (k.a >= S or z.a > S or (h*v*(1+k)).a >= S//2):
        return True
    if type(h) is Box and (z.b > 13*S//10 or c.b > 13*S//10):
        return False
    r = fun(h/2)/fun(l/2)
    s = h*fun(h)
    plus, minus = p+l+s, p+l-s
    n = fun(h,2)
    U = n*r/plus
    G = p*h*h*(1+fun(h))*r/plus
    J = p*n/(minus*r)
    tc, tz = fun(c)/fun(c,0), fun(z)/fun(z,0)
    P = U-v*v*(2*tz+2*k*k*tc+G*w*tc*tz)
    if type(h) is Box and P.a*P.b > 0:
        return True
    Q = w*(I(h/2)/2 + l*J-2*h*h*v*v*(k*k*I(c)+tz))-J*tz/tc
    if type(h) is Jet:
        return P.d, Q.d
    if Q.a*Q.b > 0:
        return True
    if k.b >= S or (h*v*(1+k)).b >= S//2:
        return False
    mass = (fun(c,0)*fun(z,0)*(1+fun(l))-p*w*z*fun(c)*sin(z))/(fun(l/2)*plus) \
        - h*v*(k*fun(c)*fun(z,0)+(1-k)*fun((1-k)*z)*p/minus)/fun(h/2)
    if mass.a <= 0:
        return False
    zero = 0*one
    a,b = equations(Jet(h,h),Jet(v,-2*v),Jet(w,zero))
    d,e = equations(Jet(h,zero),Jet(v,zero),Jet(w,one))
    return (a*e-b*d).a > 0


def negative(h,b,w):
    p = pi if type(h) is Box else Jet(pi,0*one)
    l = p-h
    if type(l) is Jet:
        l.x = Box(max(l.x.a,0),l.x.b)
    else:
        l = Box(max(l.a,0),l.b)
    k = l*w
    z = h*b
    c = k*z
    if type(h) is Box and (k.a >= S or (b*(1+k)).a >= S//2):
        return True
    if type(h) is Box and c.b >= S:
        return False
    r = fun(h/2)/fun(l/2)
    s = h*fun(h)
    plus, minus = p+l+s, p+l-s
    n = fun(h,2)
    U = n*r/plus
    G = p*h*h*(1+fun(h))*r/plus
    J = p*n/(minus*r)
    tc = fun(c)/fun(c,0)
    P = (h*h*U-2*b*b*k*k*tc)*fun(z,0)+b*b*fun(z)*(G*w*tc-2)
    if type(h) is Box and P.a*P.b > 0:
        return True
    Q = -w*(I(h/2)/2+l*J-2*b*b*k*k*I(c))*fun(z,0)+(2*w*b*b-J/tc)*fun(z)
    if type(h) is Jet:
        return P.d, Q.d
    if Q.a*Q.b > 0:
        return True
    if h.a < 3*S or b.a < 45*S//100 or w.a < 25*S//100 or w.b > 4*S//10:
        return False
    h = Box(h.a,pi.b)
    b = Box(b.a,S//2)
    w = Box(min(w.a,(1/pi).a),max(w.b,(1/pi).b))
    zero = 0*one
    a,d = negative(Jet(h,one),Jet(b,zero),Jet(w,zero))
    e,f = negative(Jet(h,zero),Jet(b,one),Jet(w,zero))
    g,j = negative(Jet(h,zero),Jet(b,zero),Jet(w,one))
    return (a*j-d*g+(e*j-f*g)/10).b < 0 and (e*j-f*g).b < 0


def exterior(h):
    s = sin(h)
    k = 2*pi-h
    return (k*k-s*s-2*pi*h*(k*fun(h,0)+s)).a > 0


def three(u,t):
    l = u*(1-t)
    if l.a > pi.b//2 or (u*(1+t)).a > pi.b:
        return True
    s = sin(l)
    k = pi+l
    h = pi-l
    A = pi*(k*fun(u)-s*t*fun(u*t))/(k*k-s*s)
    B = pi*(k*t*fun(u*t)-s*fun(u))/(k*k-s*s)
    if (4*u*(A+B)-h).a > 0 or B.b < 0:
        return True
    return A.a > 0 and (3*pi*A*A-2*h*(1-t)*(B+fun(l)*A)).a > 0


def check(f,*bounds):
    stack = [(Box(0,b.b) for b in bounds)]
    count = 0
    while stack:
        box = tuple(stack.pop())
        count += 1
        if f(*box):
            continue
        i = max(range(len(box)),key=lambda i:(box[i].b-box[i].a)*S//bounds[i].b)
        assert count < 300000 and box[i].b-box[i].a > 100, box
        for a in box[i].split():
            stack.append(box[:i]+(a,)+box[i+1:])
    print(f.__name__,count,flush=True)


# Additional tests for unequal teacher lengths
def triple(b,f):
    if (b.a>=2*S and f.a>=49*S//100) or (b.a>=3*S//2 and f.a>=3*S//4):
        return True
    d=1-f
    a=b*d
    y=b*f
    def U(t):
        return fun(t,2)+fun(t)*fun(t/2)*fun(t/2)/2
    def D(t):
        return fun(t,2)*(1+fun(t))
    N=f*f*fun(y,3)+d*d*D(a)*fun(y,0)+d*f*U(a)*fun(y)
    P=d*U(a)*fun(y)*fun(y)+f*fun(a)*fun(a)*U(y)
    return (2*U(b)*N*fun(y)-P*D(b)).a>0


def unequal_constants():
    # bounds used in excluding two rectangles for triple()
    x = 49*one/50
    assert (x-x*x*x/6-4*one/5).a>0
    for lower, target in [(2*one,51*one/50),(3*one/2,one/2)]:
        k = 2*pi-lower
        assert (2*pi*(k-5*one/4)/(k*k)-target).a>0

    # quantitative right angle construction
    l, h = 115*one/100, 116*one/100
    def root(t):
        return 1/(2*pi-t)+fun(t,0)/sin(t)-2/pi
    assert root(l).a>0 and root(h).b<0
    t = Box(l.a,h.b)
    s,c,k = sin(t),fun(t,0),2*pi-t
    N = pi*pi-(pi-t)*(pi-t)-s*s-2*(pi-t)*s*c
    M = pi/2*t*s-s+t*c
    r = M/N
    det = pi/2*s*k*(t*t-s*s)*(1/(s*s)-1/(k*k))/(16*pi*pi*pi*pi*r)
    assert r.a>3*S//10 and r.b<2*S//5 and det.a>S//200
    print("unequal constants passed")


if __name__ == '__main__':
    assert __debug__
    check(exterior,pi)
    check(three,3*pi/4,one)
    check(equations,pi,one/4,7*one)
    check(negative,pi,one/2,7*one)
    unequal_constants()
    check(triple,pi,one)

