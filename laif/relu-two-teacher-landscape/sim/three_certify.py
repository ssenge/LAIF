"""Rational interval proof for PROOF_THREE.md (default). Use --two for PROOF_LENGTHS.md.
Run with assertions enabled. S is the common denominator for all Box endpoints.
"""
from math import factorial
from functools import lru_cache

S = 10**48


class Box:
    __slots__ = ('a', 'b')

    def __init__(self, a, b):
        self.a, self.b = a, b

    def __repr__(self):
        return f"[{self.a},{self.b}]/{S}"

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


def two_teachers():
    assert __debug__
    check(exterior,pi)
    check(three,3*pi/4,one)
    check(equations,pi,one/4,7*one)
    check(negative,pi,one/2,7*one)
    unequal_constants()
    check(triple,pi,one)



# Three teachers. Angles in radians. Reuse the fixed-point arithmetic and
# entire functions above. The old certificate is available with --two.
def reduced(a, t):
    p = Jet(pi, 0*one) if type(a) is Jet else pi
    b = a*t
    U, c, J = fun(b), fun(b,0), fun(b,3)
    P = 1+U*c
    d = U/(2*P)
    s0 = fun(a)/(t*U) + d
    R = 2*(fun(a,3) - t*t*t*J*s0)/(p-2*b*b*b*J*d)
    r = a*a*a*R
    s = s0-r*d
    h = (1-r)*2*d
    E = b*h*c + p-b + 2*(p-a)*fun(a,0) - 2*(p-b)*s*c + b*r
    return E, R, r, s, h


def stable(a, t, end=False):
    _, R, r, s, h = reduced(a,t)
    if min(R.a,s.a) <= 0 or (not end and r.b >= S):
        return False
    if end:
        # r <= 1 independently certified by differentiation.
        assert h.b >= 0
        h = Box(max(h.a,0),h.b)
    b = a*t
    U, c = fun(b), fun(b,0)
    P, V = 1+U*c, 4*fun(2*b,2)
    H = h/s
    # T = 1/(pi+4D/r), with a factor a cancelled
    Z = a*a*R
    T = Z/(pi*Z+2*t*U*h)
    v = b*b*b*V
    u = b*P
    X = pi-v-b*b*b*H*U*U-v*v/pi
    Y = P-H*c*c-b*b*b*U*U*U*U/pi
    M = H*U*c+v*U*U/pi
    if min(X.a,(X*Y-b*b*b*M*M).a) <= 0:
        return False
    X = V-H*U*U-b*U*U*U*U*T
    Y = pi-u-b*H*c*c-u*u*T
    M = H*U*c+U*U*u*T
    if min(X.a,(X*Y-b*M*M).a) <= 0:
        return False
    return min((2-H).a,(2*(pi-b)-b*H-2*b*b/pi).a)>0


A = 2*pi/3
cut = A-one/100
zrange = Box(36*S//100,53*S//100)


def endpoint():
    # Bound derivatives at FIXED z over the entire cap.
    a = Jet(Box(cut.a,A.b),one)
    def curve(z):
        t = (Jet(A,0*one)-a)*z + one/2
        return reduced(a,t)
    assert curve(Box(zrange.a,zrange.a))[0].d.a > 0
    assert curve(Box(zrange.b,zrange.b))[0].d.b < 0
    assert curve(zrange)[2].d.a > 0
    assert (A*zrange).b < 3*S//2
    t = one/2+Box(0,(A-cut).b)*zrange
    assert t.b < S and (a.x*t).b < pi.a//2
    assert reduced(Jet(a.x,0*one),Jet(t,one))[0].d.a > 0
    assert stable(a.x,t,True)
    print("upper endpoint passed")
    return t


def slab(a):
    # Find signed faces by interval bisection. No monotonicity assumed.
    lo, hi = 48*S//100, 84*S//100
    def value(j):
        return reduced(a,Box(j,j))[0]
    if value(lo).b >= 0 or value(hi).a <= 0:
        return False
    left, right = lo, hi
    for _ in range(13):
        m = (left+right)//2
        e = value(m)
        if e.b < 0:
            lo = left = m
        elif e.a > 0:
            hi = right = m
        else:
            right = m
    left = right
    right = hi
    for _ in range(13):
        if hi-lo <= S//8000:
            break
        m = (left+right)//2
        if value(m).a > 0:
            hi = right = m
        else:
            left = m
    assert 0 < lo < hi < S and value(lo).b < 0 < value(hi).a
    t = Box(lo,hi)
    b = a*t
    if (a+b).b >= pi.a or 2*b.b >= pi.a or not stable(a,t):
        return False
    if reduced(Jet(a,0*one), Jet(t,one))[0].d.a > 0:
        return t
    return False


def three_teachers():
    neighbor = endpoint()
    join = cut
    stack = [Box(0,cut.b)]
    count = 0
    while stack:
        a = stack.pop()
        count += 1
        t = slab(a)
        if t:
            assert a.b == join.b
            hull = Box(min(t.a,neighbor.a),max(t.b,neighbor.b))
            assert reduced(Jet(join,0*one),Jet(hull,one))[0].d.a > 0
            neighbor, join = t, Box(a.a,a.a)
            continue
        assert count < 50000 and a.b-a.a > S//10**8, a
        stack.extend(a.split())
    assert join.a == 0
    print("main interval passed:",(count+1)//2,"slabs")


if __name__ == '__main__':
    import sys
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if sys.argv[1:] == ['--two']:
        two_teachers()
    else:
        three_teachers()
