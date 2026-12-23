"""Single-process numerical cross-checks for PROOF_LENGTHS.md. No proof decisions."""
from math import sin, cos, tan, atan2, pi, sqrt, fsum
from random import Random

rng = Random(31)
count = 0


def near(x, y, tol=2e-8):
    global count
    count += 1
    assert abs(x-y) <= tol*(1+abs(y)), (x,y,tol)


def u(t):
    return cos(t), sin(t)


def v(t):
    return -sin(t), cos(t)


def scale(k, x):
    return tuple(k*a for a in x)


def add(*xs):
    return tuple(map(fsum, zip(*xs)))


def sub(x, y):
    return add(x, scale(-1,y))


def dot(x, y):
    return fsum(a*b for a,b in zip(x,y))


def norm(x):
    return sqrt(dot(x,x))


def det(x, y):
    return x[0]*y[1]-x[1]*y[0]


def angle(x, y):
    # Stable in the plane, also for tiny angles in three dimensions.
    a,b = scale(1/norm(x),x), scale(1/norm(y),y)
    return 2*atan2(norm(sub(a,b)), norm(add(a,b)))


def K(g):
    return (sin(g)+(pi-g)*cos(g))/pi


def kernel(x, y):
    return norm(x)*norm(y)*K(angle(x,y))/2


def loss(T, W):
    return fsum(s*kernel(x,y) for A,B,s in
                [(T,T,.5),(W,W,.5),(T,W,-1)] for x in A for y in B)


def force(T, W, b):
    def term(a):
        g = angle(a,b)
        return add(scale(norm(a)*sin(g)/norm(b),b),scale(pi-g,a))
    return scale(1/(2*pi),sub(add(*map(term,T)),add(*map(term,W))))


def signed(T, W, fun):
    return fsum(map(fun,T))-fsum(map(fun,W))


def q(T,W,t):
    return signed(T,W,lambda a: abs(dot(a,v(t))))


def deriv(fun,t,h=1e-5):
    return (fun(t+h)-fun(t-h))/(2*h)


def second(fun,h=1e-4):
    return (fun(h)-2*fun(0)+fun(-h))/h**2


def integrate(fun,a,b,n=64):
    h = (b-a)/n
    return h/3*fsum(fun(a+i*h)*(1 if i in (0,n) else 2 if i%2==0 else 4)
                    for i in range(n+1))


def pieces(fun, cuts):
    c = sorted(set(cuts))
    return fsum(integrate(fun,a,b,120) for a,b in zip(c,c[1:]))


def solve(A, b):
    M = [list(row)+[rhs] for row,rhs in zip(A,b)]
    determinant = 1.
    for i in range(len(b)):
        k = max(range(i,len(b)),key=lambda j: abs(M[j][i]))
        if i != k:
            M[i],M[k] = M[k],M[i]
            determinant *= -1
        p = M[i][i]
        determinant *= p
        M[i] = scale(1/p,M[i])
        for j in range(len(b)):
            if j != i:
                M[j] = sub(M[j],scale(M[j][i],M[i]))
    return tuple(row[-1] for row in M), determinant


def hessian(fun,x,h=.0002):
    basis = [tuple(float(i==j) for i in range(len(x))) for j in range(len(x))]
    def quad(b):
        return second(lambda t:fun(add(x,scale(t,b))),h)
    return [[(quad(add(a,b))-quad(sub(a,b)))/4 for b in basis] for a in basis]


def basic():
    T = [u(0),scale(.61,u(1.4))]
    ts = [-.67,.24,1.04]
    W = [scale(r,u(t)) for r,t in zip([.23,.81,.31],ts)]
    D = sub(add(*T),add(*W))
    cuts = [0,2*pi]+[(a+s*pi/2)%(2*pi) for a in ts+[0,1.4] for s in (-1,1)]
    def R(t):
        return signed(T,W,lambda a:max(dot(a,u(t)),0))
    near(pieces(lambda t:R(t)**2,cuts)/(2*pi),loss(T,W))
    for t in [-.5,.4,1.7,2.4]:
        F = force(T,W,u(t))
        near(norm(sub(add(F,force(T,W,u(t+pi))),scale(.5,D))),0)
        near(q(T,W,t),R(t+pi/2)+R(t-pi/2))
        for i in range(2):
            # Keep the one-sided limits at the two gate edges.
            bounds = [t-pi/2,t+pi/2]
            bounds += [a+j*pi/2 for a in ts+[0,1.4] for j in (-1,1,3)
                       if abs(a+j*pi/2-t)<pi/2]
            near(F[i],pieces(lambda y:R(y)*u(y)[i],bounds)/pi)
            near(deriv(lambda z:force(T,W,u(z))[i],t),q(T,W,t)*v(t)[i]/pi)
        near(second(lambda z:q(T,W,t+z)), -q(T,W,t),2e-7)
    for t,mass in zip(ts+[0,1.4],[-norm(w) for w in W]+[1,.61]):
        jump = (q(T,W,t+1e-6)+q(T,W,t-1e-6)-2*q(T,W,t))/1e-6
        near(jump,2*mass,2e-6)
    H = [u(.23),u(-.98),u(.54)]
    # Integrate the constant-gate pieces with the gate evaluated at the midpoint.
    c = sorted(cuts)
    square = 0
    for a,b in zip(c,c[1:]):
        square += integrate(lambda y:sum(dot(k,u(y)) for k,t in zip(H,ts)
                          if cos((a+b)/2-t)>0)**2,a,b,160)
    predicted = square/pi-sum(q(T,W,t)*dot(k,v(t))**2/(pi*norm(w))
                              for t,k,w in zip(ts,H,W))
    def path(z):
        return loss(T,[add(w,scale(z,k)) for w,k in zip(W,H)])
    near(deriv(path,0),-sum(dot(force(T,W,w),k) for w,k in zip(W,H)))
    near(second(path),predicted,1e-6)
    near(loss(T,W),dot(D,D)/8+pieces(lambda t:q(T,W,t)**2,
         [0,pi,1.4]+[t%pi for t in ts])/(4*pi))
    # Direct independent-sector representation (5).
    ends = ts+[ts[0]+pi]
    val = dot(D,D)/8
    for j,(l,r) in enumerate(zip(ends,ends[1:]),1):
        coeff = add(*(scale(1 if i>=j else -1,w) for i,w in enumerate(W)))
        def residual(t):
            if j==len(W):
                return 2*sum(max(dot(w,v(t)),0) for w in T)-dot(D,v(t))
            return sum(abs(dot(w,v(t))) for w in T)-dot(coeff,v(t))
        mid = (l+r)/2
        near(residual(mid),q(T,W,mid))
        val += pieces(lambda t:residual(t)**2,[l,r]+[x for x in (0,1.4) if l<x<r])/(4*pi)
    near(val,loss(T,W))


def p(t):
    return scale(1/pi,add((sin(abs(t)),0),scale(pi-abs(t),u(t))))


def N(t):
    return pi*pi-(pi-t)**2-sin(t)**2-2*(pi-t)*sin(t)*cos(t)


def A(t):
    return t*sin(t)


def B(t):
    return sin(t)-t*cos(t)


def M(a,t):
    return A(a)*A(t)-B(a)*B(t)


def H(t):
    return 1/tan(t)+1/(2*pi-t)


def limiting(a,x):
    d,b = x[:2],x[2:]
    r = norm(b)
    t = atan2(b[1],b[0])
    return (dot(d,d)+r*r+1-2*r*K(angle(b,u(a)))+
            2*dot(d,sub(scale(r,p(t)),p(a))))/4


def small_teacher():
    for a in [.25,.8,pi/2,2.,2.6,2.9]:
        l,h = 0,pi-a
        for _ in range(60):
            t = (l+h)/2
            if H(t)>B(a)/A(a):
                l=t
            else:
                h=t
        near(H(t),B(a)/A(a))
        r = M(a,t)/N(t)
        d = sub(p(a),scale(r,p(-t)))
        b = scale(r,u(-t))
        x = d+b
        near(N(t),pi*pi*(1-dot(p(t),p(t))))
        near(M(a,t),pi*pi*(K(a+t)-dot(p(a),p(-t))))
        near(limiting(a,x),(N(a)-2*r*M(a,t)+r*r*N(t))/(4*pi*pi))
        assert limiting(a,x)>0 and r>0
        for y in [t,t*.84]:
            k = 2*pi-y
            delta = y*y-sin(y)**2
            n1 = 4*(pi-y)*sin(y)**2
            near(deriv(N,y),n1)
            near(N(y)*deriv(B,y)-n1*B(y)/2,k*sin(y)*delta)
            near(N(y)*deriv(A,y)-n1*A(y)/2,(sin(y)+k*cos(y))*delta)
            near(deriv(lambda z:M(a,z)/sqrt(N(z)),y),
                 A(a)*k*sin(y)*delta*(H(y)-B(a)/A(a))/N(y)**1.5)
            near(deriv(H,y),1/k**2-1/sin(y)**2,1e-7)
        if a in (.8,pi/2,2.):
            hess = hessian(lambda z:limiting(a,z),x,.00005)
            expected = (A(a)*(2*pi-t)*sin(t)*(t*t-sin(t)**2)*
                        (1/sin(t)**2-1/(2*pi-t)**2)/(16*pi**4*r))
            near(solve(hess,(0,)*4)[1],expected,2e-7)
            for i in range(1,5):
                assert solve([row[:i] for row in hess[:i]],(0,)*i)[1]>0
            rho = .00001
            T = [u(0),scale(rho,u(a))]
            W = [add(u(0),scale(rho,d)),scale(rho,b)]
            near(loss(T,W)/rho**2,limiting(a,x),5e-6)
            near(q(T,W,-t)/rho,abs(dot(u(a),v(-t)))-dot(d,v(-t)))
    # Solve the original gradient equations, then test both Hessians.
    T = [u(0),(0,.01)]
    x = (1.001271,.007036,.001441,-.00312)
    def gradient(z):
        W = [z[:2],z[2:]]
        return scale(-1,force(T,W,W[0])+force(T,W,W[1]))
    for _ in range(5):
        jac = [[deriv(lambda t:gradient(x[:j]+(t,)+x[j+1:])[i],x[j],1e-7)
                for j in range(4)] for i in range(4)]
        x = sub(x,solve(jac,gradient(x))[0])
    near(norm(gradient(x)),0,1e-12)
    for i in range(1,5):
        assert solve([row[:i] for row in jac[:i]],(0,)*i)[1]>0
    W = [x[2:],x[:2]]
    assert loss(T,W)>0
    C = [[((pi-angle(w,b))-(q(T,W,atan2(w[1],w[0]))/norm(w) if i==j else 0))
           /(2*pi) for j,b in enumerate(W)] for i,w in enumerate(W)]
    normal = hessian(lambda z:loss([w+(0,) for w in T],
                    [w+(y,) for y,w in zip(z,W)]),(0.,0.),2e-6)
    for i,w in enumerate(W):
        near(norm(sub(add(*(scale(c,b) for c,b in zip(C[i],W))),
             add(*(scale((pi-angle(w,b))/(2*pi),b) for b in T)))),0)
        for j in range(2):
            near(C[i][j],normal[i][j],1e-4)
    assert C[0][0]>0 and det(*C)>0
    print("right angle, rho = 0.01",x,"loss",loss(T,W),"normal determinant",det(*C))

def inner(x,y):
    g = x+y
    return 2*(g*y*sin(x)-sin(g)*x*sin(y))/(g*g-sin(g)**2)


def outer(z,y):
    h = z+y
    k = 2*pi-h
    return 2*pi*(k*sin(y)-sin(h)*sin(z))/(k*k-sin(h)**2)


def intervals():
    for _ in range(40):
        g = rng.uniform(.25,pi-.01)
        s,c = sin(g),cos(g)
        d = g*g-s*s
        A,B,L,J = scale(pi/d,(s*s,g-s*c,g*s,s-g*c))
        mat = [[2/pi*integrate(lambda t:v(t)[i]*v(t)[j],0,g,320)
                for i in range(2)] for j in range(2)]
        near(mat[0][0],(g-s*c)/pi)
        near(mat[1][1],(g+s*c)/pi)
        near(mat[0][1],-s*s/pi)
        near(det(*mat),d/pi**2)
        D = u(.79)
        coef = solve(mat,D)[0]
        near(dot(v(0),coef),A*D[0]+B*D[1])
        near(dot(v(g),coef),-L*D[0]-J*D[1])
        near((L-s)*(B-1)-A*(J+c),s*((pi-g)**2-s*s)/d)
        near((L+s)*(B-1)-A*(J-c),s*(2*pi*(pi-g)-(pi-g)**2+s*s)/d)
        x = g*rng.uniform(.09,.91)
        y = g-x
        U,V = inner(x,y),inner(y,x)
        near(g*U+s*V,2*y*sin(x))
        near(g*V+s*U,2*x*sin(y))
        near(g*sin(x)+s*sin(y)-2*pieces(lambda t:abs(sin(t-x))*cos(t),[0,x,g]),
             2*y*sin(x))
        def gap(t):
            return (abs(sin(t-x))-
                    ((sin(x)-U)*sin(g-t)+(sin(y)-V)*sin(t))/s)
        for i in range(2):
            near(pieces(lambda t:gap(t)*v(t)[i],[0,x,g]),0)
        left,right = outer(y,x),outer(x,y)
        k = 2*pi-g
        near(k*right+s*left,2*pi*sin(y))
        near(k*left+s*right,2*pi*sin(x))
        def ext(t):
            return (right*sin(pi-t)+left*sin(t-g))/s
        D = tuple(2/pi*integrate(lambda t:ext(t)*v(t)[i],g,pi,320) for i in range(2))
        for t in (g,(pi+g)/2,pi):
            near(ext(t)+dot(D,v(t)),2*sin(t-x))
        near(deriv(lambda w:2*pi-x-w-sin(x+w)*sin(x)/sin(w),y,1e-6),
             -1+(sin(x)/sin(y))**2)
        H,c = g/2,x-g/2
        near(V-U,2*(2*c*sin(H)*cos(c)-g*cos(H)*sin(c))/(g-s))
        near(right-left,-4*pi*cos(H)*sin(c)/(k-s))
        # The removable factors in the sign certificate.
        def sinc(t):
            return sin(t)/t
        def j(t):
            return (sinc(t)-cos(t))/t**2
        def du(t):
            return (1-sinc(t))/t**2+sinc(t)*sinc(t/2)**2/2
        def dd(t):
            return (1-sinc(t))*(1+sinc(t))/t**2
        f = y/g
        n = lambda w:(x+w)*x*sin(w)-w*sin(x)*sin(x+w)
        n0 = f*f*j(y)+(1-f)**2*dd(x)*cos(y)+f*(1-f)*du(x)*sinc(y)
        p0 = (1-f)*du(x)*sinc(y)**2+f*sinc(x)**2*du(y)
        near(n0,n(y)/(x*x*y*g*g))
        near(p0,(deriv(n,y,1e-6)*sin(y)-n(y)*cos(y))/(x*x*y*y*g),1e-6)
        near(deriv(lambda w:inner(w,x)/sin(w),y,1e-6),
             2*x*x*y*y*g**5*(p0*dd(g)-2*du(g)*n0*sinc(y))/(d*sin(y))**2,1e-6)


def three_rays():
    # Build matching inner and exterior pieces at a sample stationary point.
    h,y = 1.5,.375
    z = h-y
    L,R = outer(y,z),outer(z,y)
    l,r = 0,z
    for _ in range(60):
        a = (l+r)/2
        if inner(y,a)<R:
            l=a
        else:
            r=a
    g = z-a
    mid = inner(a,y)
    l,r = 0,g
    for _ in range(60):
        x = (l+r)/2
        if inner(g-x,x)*L < inner(x,g-x)*mid:
            l=x
        else:
            r=x
    p = L/inner(x,g-x)
    T = [scale(p,u(x)),scale(-1,u(z))]
    ts = (0,g,h)
    mass = solve([[abs(sin(t-b)) for t in ts] for b in ts],
                 [q(T,[],t)-value for t,value in zip(ts,(L,mid,R))])[0]
    assert min(mass)>0
    W = [scale(m,u(t)) for m,t in zip(mass,ts)]
    for w in W:
        near(norm(force(T,W,w)),0)
    # On a fixed sector the optimal fitted sinusoid's coefficients are
    # determined by the two endpoint values. Vary only the last boundary.
    def fitted(b):
        outer_left, outer_right = outer(b-z,z),outer(z,b-z)
        vals = [(L,mid),(inner(a,b-z),inner(b-z,a)),(outer_right,outer_left)]
        C = []
        for i,(l,r) in enumerate([(0,g),(g,b),(b,pi)]):
            def target(t):
                if i==2:
                    return 2*sum(max(dot(w,v(t)),0) for w in T)
                return q(T,[],t)
            C.append(solve([v(l),v(r)],sub((target(l),target(r)),vals[i]))[0])
        c1,c2,D = C
        total = sub(add(*T),D)
        return [scale(.5,sub(total,c1)),scale(.5,sub(c1,c2)),scale(.5,add(total,c2))]
    for a0,b0 in zip(fitted(h),W):
        near(norm(sub(a0,b0)),0)
    curvature = R*deriv(lambda t:inner(t-z,a)-outer(z,t-z),h)/(2*pi)
    # Free fit differs from actual loss by the boundary displacement squares.
    fitted_velocities = [deriv(lambda t:atan2(*reversed(fitted(t)[i])),h) for i in range(3)]
    correction = sum(m*q(T,W,t)*(speed-(i==2))**2/pi for i,(m,t,speed)
                     in enumerate(zip(mass,ts,fitted_velocities)))
    # The last mass is small, so cancel the leading step-size error.
    path = lambda d: loss(T,fitted(h+d))
    observed = (4*second(path,.00015)-second(path,.0003))/3
    near(observed,curvature-correction,1e-6)
    assert observed<0 and curvature<0
    print("three-ray sample, masses",mass,"directional curvature",observed)


def antipodal():
    for h in (.3,1.,2.,2.8):
        s,H = sin(h),h/2
        Q = h*(2*pi-h+s)/(2*pi*(h+s)-h*(2*pi-h+s))
        r = (1+Q)*sin(H)/(h+s)
        T = [u(0),(-Q,0)]
        W = [scale(r,u(t)) for t in (-H,H)]
        for w in W:
            near(norm(force(T,W,w)),0)
        near(q(T,W,H),(1+Q)*h*sin(H)/(h+s))
        near(q(T,W,H),2*pi*Q*sin(H)/(2*pi-h+s))
        P = lambda t:K(t)+Q*K(pi-t)
        near(pi*deriv(P,h),((1+Q)*h-pi)*s)
        M = hessian(lambda x:loss(T,[x[:2],x[2:]]),W[0]+W[1])
        # Odd subspace for the exchange plus reflection symmetry.
        a,b = (1,0,-1,0),(0,1,0,1)
        bilinear = lambda x,y:dot(x,[dot(row,y) for row in M])
        assert bilinear(a,a)*bilinear(b,b)-bilinear(a,b)**2<0

    def integrals(p,z,beta,eps):
        cuts = sorted(set([0]+[abs(w) for w in z]))
        def fun(t):
            plus,minus = [sum(a*max(0,sign*w-t) for a,w in zip(p,z))
                          for sign in (-1,1)]
            return (plus**2+minus**2-beta*t*(plus+minus))/(1+(eps*t)**2)**2
        return pieces(fun,cuts)
    for p,z,beta in [((1/3,)*3,(-1.,0.,1.),.5),((.2,.3,.5),(-1.,-.5,.7),.8),
                      ((.4,.6),(1.,-2/3),1.),((.5,.5),(1.,-1.),.7)]:
        near(dot(p,z),0)
        T = [u(0),(-beta,0)]
        W = [scale(a,u(0)) for a in p]
        eps = .02
        W1 = [(a,a*eps*w) for a,w in zip(p,z)]
        actual = pi*(loss(T,W1)-loss(T,W))/eps**3
        near(actual,integrals(p,z,beta,eps))
        leading = integrals(p,z,beta,0)
        near(actual,leading,.0002)
        num = integrals(p,z,0,0)
        den = sum(a*abs(w)**3 for a,w in zip(p,z))/6
        near(num-beta*den,leading)
        if sum(w!=0 for w in z)==2:
            a,b = [a for a,w in zip(p,z) if w]
            near(num/den,2*(1/a+1/b)/(1/a**2+1/b**2))
        # Hold p_i z_i fixed in the two sign groups.
        factors = [1.05 if w>0 else .96 if w<0 else 1 for w in z]
        p1 = tuple(a*k for a,k in zip(p,factors))
        z1 = tuple(w/k for w,k in zip(z,factors))
        parts = 0
        for sign,k in ((1,1.05),(-1,.96)):
            side = [max(0,sign*w) for w in z]
            parts += integrals(p,side,0,0)/k-beta*sum(
                     a*w**3 for a,w in zip(p,side))/(6*k*k)
        near(integrals(p1,z1,beta,0),parts)


if __name__ == "__main__":
    assert __debug__
    basic()
    small_teacher()
    intervals()
    three_rays()
    antipodal()
    print(count, "floating point comparisons passed")

