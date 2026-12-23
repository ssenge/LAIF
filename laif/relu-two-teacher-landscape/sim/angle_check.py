"""Floating point checks, independent of the rational inequalities in angle_certify.py, for PROOF_ANGLE.md."""
from math import pi, sin, cos, tan, atan2, radians, degrees, sqrt, hypot


def bisect(f, a, b):
    assert f(a) <= 0 <= f(b)
    for _ in range(60):
        m = (a+b)/2
        if f(m) < 0:
            a = m
        else:
            b = m
    return (a+b)/2


def solve(z):
    def equations(h, c):
        s = sin(h)
        A = pi*(h+s)/(2*pi-h+s)
        B = pi*(h-s)/(2*pi-h-s)
        t, w, T = tan(c), tan(z), tan(h/2)
        return ((h-A)*T-2*c*t-2*z*w-A*T*t*w,
                2*c-(h-B)*t/T-(2*z*t+B/T)*w)
    def offset(h):
        if equations(h,0)[0] <= 0:
            return 0
        return bisect(lambda c: -equations(h,c)[0],0,1.3)
    h = bisect(lambda h: equations(h,offset(h))[1],2*z,pi-1e-5)
    c = offset(h)
    assert 0 < c < z and c+z < h/2
    assert max(map(abs,equations(h,c))) < 1e-10
    return h,c


def kernel(t):
    g = abs(atan2(sin(t),cos(t)))
    return (sin(g)+(pi-g)*cos(g))/pi


def grad(W,T):
    out = []
    for a,_ in W:
        x = y = 0.
        for b,r in W+[(b,-1) for b in T]:
            g = abs(atan2(sin(a-b),cos(a-b)))
            x += r*(sin(g)*cos(a)+(pi-g)*cos(b))
            y += r*(sin(g)*sin(a)+(pi-g)*sin(b))
        out.extend([x/(2*pi),y/(2*pi)])
    return out


def mineig(W,T):
    # Central differences in Cartesian coordinates followed by Jacobi rotations.
    def column(i):
        def perturb(e):
            V = []
            for j,(a,r) in enumerate(W):
                x = r*cos(a)+e*(i==2*j)
                y = r*sin(a)+e*(i==2*j+1)
                V.append((atan2(y,x),hypot(x,y)))
            return grad(V,T)
        e = 1e-6
        return [(x-y)/(2*e) for x,y in zip(perturb(e),perturb(-e))]
    A = [column(i) for i in range(4)]
    for _ in range(80):
        a,i,j = max((abs(A[i][j]),i,j) for i in range(4) for j in range(i))
        if a < 1e-10:
            break
        t = atan2(2*A[i][j],A[i][i]-A[j][j])/2
        c,s = cos(t),sin(t)
        for k in range(4):
            x,y = A[i][k],A[j][k]
            A[i][k],A[j][k] = c*x+s*y,c*y-s*x
        for k in range(4):
            x,y = A[k][i],A[k][j]
            A[k][i],A[k][j] = c*x+s*y,c*y-s*x
    assert max(abs(A[i][j]) for i in range(4) for j in range(i)) < 1e-7
    return min(A[i][i] for i in range(4))


critical = 2*bisect(lambda a:tan(a)+a-pi,0,1.5)
print('threshold',degrees(critical))
assert abs(degrees(critical)-127.521476444374) < 1e-10
ref = {140:.43329,150:.46829,160:.48872}
for angle in (127.53,128,130,135,140,150,160,170,175,179,179.9):
    a = radians(angle)/2
    z = pi/2-a
    T = [-a,a]
    h,c = solve(z)
    # Reversed left line at pi+a, forward right line at 2*pi-a.
    l = pi-h
    p,q = -pi/2-c-h/2, -pi/2-c+h/2
    x,Z = h/2+c-z,h/2+c+z
    k,s = pi+l,sin(h)
    L = 2*pi*(k*sin(x)-s*sin(h-x))/(k*k-s*s)
    R = 2*pi*(k*sin(h-x)-s*sin(x))/(k*k-s*s)
    r = (sin(h-x)+sin(h-Z)-R)/s
    t = (sin(x)+sin(Z)-L)/s
    W = [(p,r),(q,t)]
    assert 0 < r < t and max(map(abs,grad(W,T))) < 1e-9
    assert max(map(abs,grad([(p,r/3),(p,2*r/3),(q,t)],T))) < 1e-9
    norm = 2*(1+kernel(2*a))
    ratio = 1-(r*r+t*t+2*r*t*kernel(h))/norm
    eigen = mineig(W,T)
    assert eigen < 0 and ratio > 0
    if angle in ref:
        assert abs(ratio-ref[angle]) < 5e-6
    print('%6.2f  %10.5f %10.5f %9.6f %9.6f %10.7f %12.7g' %
          (angle,-degrees(q),-degrees(p),t,r,ratio,eigen))
    d = bisect(lambda b:tan(b)/b-tan(a)/(pi-a),1e-8,a)
    assert max(map(abs,grad([(d,sum(kernel(d-b) for b in T))],T))) < 1e-11


def verify_identities():
    """Compare the rescaled residuals to the two endpoint tests away from roots."""
    from random import Random
    rng = Random(22)
    for _ in range(250):
        h = rng.uniform(.25,pi-.05)
        l = pi-h
        z = rng.uniform(.08,.38)*h
        c = rng.choice([-1,1])*rng.uniform(.1,.8)*min(z,h/2-z)
        H = h/2
        x,Z = H+c-z,H+c+z
        s,k = sin(h),pi+l
        A,B = pi*(h+s)/(k+s),pi*(h-s)/(k-s)
        L = 2*pi*(k*sin(x)-s*sin(h-x))/(k*k-s*s)
        R = 2*pi*(k*sin(h-x)-s*sin(x))/(k*k-s*s)

        def error(t):
            return 2*(h*(h-t)*sin(t)-s*t*sin(h-t))/(h*h-s*s)
        left = error(x)+error(Z)-L
        right = error(h-x)+error(h-Z)-R
        scale = 4*sin(H)*cos(c)*cos(z)
        P = (h+s)*tan(H)*(left+right)/scale
        Q = (h-s)*(right-left)/scale
        w = abs(c)/(l*z)
        d = abs(c)
        sinc = lambda t:sin(t)/t
        tau = lambda t:tan(t)/t
        I = lambda t:(1-t/tan(t))/t**2
        n = (1-sinc(h))/h**2
        r = sinc(H)/sinc(l/2)
        U = n*r/(k+s)
        G = pi*h*h*(1+sinc(h))*r/(k+s)
        J = pi*n/((k-s)*r)
        j = l*w
        if c > 0:
            v = z/h**2
            p0 = U-v*v*(2*tau(z)+2*j*j*tau(c)+G*w*tau(c)*tau(z))
            q0 = w*(I(H)/2+l*J-2*h*h*v*v*(j*j*I(c)+tau(z)))-J*tau(z)/tau(c)
            assert abs(P-h**4*p0) < 1e-10
            assert abs(Q-l*z*tau(c)*h*h*q0) < 1e-10
            mass = (cos(c)*cos(z)*(1+sinc(l))-pi*w*z*sinc(c)*sin(z))/(sinc(l/2)*(k+s)) \
                   -h*v*(j*sinc(c)*cos(z)+(1-j)*sinc(z-c)*pi/(k-s))/sinc(H)
            assert abs(2*s*mass-sin(h-x)-sin(h-Z)+R) < 1e-10
        else:
            b = z/h
            pm = (h*h*U-2*b*b*j*j*tau(d))*cos(z)+b*b*sinc(z)*(G*w*tau(d)-2)
            qm = -w*(I(H)/2+l*J-2*b*b*j*j*I(d))*cos(z)+(2*w*b*b-J/tau(d))*sinc(z)
            assert abs(P*cos(z)-h*h*pm) < 1e-10
            assert abs(Q*cos(z)-l*z*tau(d)*h*h*qm) < 1e-10


verify_identities()
