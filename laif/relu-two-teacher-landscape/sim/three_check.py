"""Floating point diagnostics for PROOF_THREE.md. Standard library only."""
import math
from math import pi, sin, cos, sqrt, hypot, atan2, radians, degrees
import three_certify as cert

A = 2*pi/3


def close(x, y, tol=2e-10):
    assert abs(x-y) <= tol*(1+abs(y)), (x,y,tol)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def mul(x,c):
    return [c*a for a in x]


def add(*xs):
    return list(map(sum,zip(*xs)))


def unit(t):
    return [cos(t),sin(t),0.]


def norm(x):
    return hypot(*x)


def angle(x,y):
    return atan2(hypot(*(x[i]*y[j]-x[j]*y[i] for i,j in [(0,1),(1,2),(2,0)])),dot(x,y))


def kernel(x,y):
    g = angle(x,y)
    return (norm(x)*norm(y)*sin(g)+(pi-g)*dot(x,y))/(2*pi)


def force_term(x,y):
    g = angle(x,y)
    return add(mul(x,norm(y)*sin(g)/norm(x)),mul(y,pi-g))


def grad(W,T):
    return [mul(add(*(force_term(x,y) for y in W),
                    *(mul(force_term(x,y),-1) for y in T)),1/(2*pi)) for x in W]


def loss(W,T):
    return math.fsum(s*kernel(x,y) for X,Y,s in [(W,W,1),(T,T,1),(W,T,-2)]
                     for x in X for y in Y)/2


def q(x,W,T):
    return sum(norm(y)*sin(angle(x,y)) for y in T)-sum(norm(y)*sin(angle(x,y)) for y in W)


def residual_hessian(x,W,T,h):
    e = mul(x,1/norm(x))
    return -q(x,W,T)/norm(x)*(2*(h[0]**2+h[1]**2-dot(h,e)**2)+h[2]**2)


def quadratic(W,T,D):
    # General planar gate intersections, with a third coordinate.
    total = sum(residual_hessian(x,W,T,h) for x,h in zip(W,D))
    for x,h in zip(W,D):
        for y,k in zip(W,D):
            g = angle(x,y)
            l = atan2(x[1],x[0])+atan2(y[1],y[0])
            total += (pi-g)*dot(h,k)+sin(g)*(cos(l)*(h[0]*k[0]-h[1]*k[1])
                                              +sin(l)*(h[0]*k[1]+h[1]*k[0]))
    return total


def delta(W,D,e):
    return [add(x,mul(h,e)) for x,h in zip(W,D)]


def fd(W,T,D):
    # Cancel the first-order error at parallel and antiparallel pairs.
    def deriv(e):
        return sum(dot(g,h) for g,h in zip(grad(delta(W,D,e),T),D))
    e = 1e-5*min(map(norm,W))
    close(deriv(0),(loss(delta(W,D,e),T)-loss(delta(W,D,-e),T))/(2*e),2e-7)
    def second(e):
        return pi*(deriv(e)-deriv(-e))/e
    approx = 2*second(e/2)-second(e)
    close(approx,quadratic(W,T,D),2e-6)


def trig(x):
    if abs(x)<.1:
        return [sum((-x*x)**n*(2*n+2 if j==3 else 1)/math.factorial(2*n+k)
                    for n in range(10)) for j,k in enumerate([0,1,3,3])]
    return cos(x),sin(x)/x,(1-sin(x)/x)/x**2,(sin(x)/x-cos(x))/x**2


def scalar(a,t):
    b = a*t
    c,U,_,J = trig(b)
    ca,Ua,_,Ja = trig(a)
    d = U/(2*(1+U*c))
    s0 = Ua/(t*U)+d
    R = 2*(Ja-t**3*J*s0)/(pi-2*b**3*J*d)
    r = a**3*R
    s = s0-r*d
    h = 2*d*(1-r)
    return b*h*c+pi-b+2*(pi-a)*ca-2*(pi-b)*s*c+b*r,R,r,s,h


def root(a):
    l,u = .48,.84
    for _ in range(55):
        t = (l+u)/2
        if scalar(a,t)[0]<0:
            l=t
        else:
            u=t
    return (l+u)/2


def point(x):
    n = round(x*cert.S)
    return cert.Box(n,n)


def mid(I):
    return (I.a+I.b)/(2*cert.S)


def derivatives(a,t):
    for x in [a,a*t,2*a*t]:
        for j,y in enumerate(trig(x)):
            close(mid(cert.fun(point(x),j)),y)
    for da,dt in [(0,1),(1,-.45)]:
        out = cert.reduced(cert.Jet(point(a),point(da)),cert.Jet(point(t),point(dt)))
        e = 1e-5
        plus,minus = [scalar(a+k*da,t+k*dt) for k in (e,-e)]
        for z,y,p,m in zip(out,scalar(a,t),plus,minus):
            close(mid(z.x),y)
            close(mid(z.d),(p-m)/(2*e),2e-8)


def blocks(a,t,W,T):
    b = a*t
    _,R,r,s,h = scalar(a,t)
    c,U,_,_ = trig(b)
    P,V = 1+U*c,4*trig(2*b)[2]
    u,v,H = b*P,b**3*V,h/s
    close(u,b+sin(b)*c)
    close(v,b-sin(b)*c)
    D = s*sin(b)-sin(a)
    close(D,b*U*h/2)
    close(q(W[2],W,T),-2*D)
    close(q(W[0],W,T),b*h)
    Z = a*a*R
    inv = Z/(pi*Z+2*t*U*h)
    close(inv,1/(pi+4*D/r))
    for even in [True,False]:
        sign = 1 if even else -1
        if even:
            x,y,j,k,l = pi-v,u,v,-sin(b)**2,pi
            X = pi-v-b**3*H*U**2-v*v/pi
            Y = P-H*c*c-b**3*U**4/pi
            M = H*U*c+v*U**2/pi
            scaled = X,b*Y,b*b*M
            assert X>0 and X*Y>b**3*M*M
        else:
            x,y,j,k,l = v,pi-u,-sin(b)**2,u,pi+4*D/r
            X = V-H*U**2-b*U**4*inv
            Y = pi-u-b*H*c*c-u*u*inv
            M = H*U*c+U**2*u*inv
            scaled = b**3*X,Y,b*b*M
            assert X>0 and X*Y>b*M*M
        xx,yy,xy = x-b*H*sin(b)**2,y-b*H*c*c,b*H*sin(b)*c
        for z,w in zip(scaled,(xx-j*j/l,yy-k*k/l,xy-j*k/l)):
            close(z,w)
        for i,o,p in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)]:
            row = [i/sqrt(2),o/sqrt(2),0]
            dr = [row,[sign*row[0],-sign*row[1],0],[p,0,0] if even else [0,p,0]]
            close(quadratic(W,T,dr),2*(xx*i*i+yy*o*o+2*xy*i*o)
                  +2*sqrt(2)*(j*i+k*o)*p+l*p*p)
    assert 2>H and 2*(pi-b)-b*H>2*b*b/pi
    for i,o,p in [(1,0,0),(0,1,0),(0,0,1),(1,1,1)]:
        dr = [[0,0,(i+o)/sqrt(2)],[0,0,(i-o)/sqrt(2)],[0,0,p]]
        close(quadratic(W,T,dr),(2*(pi-b)-b*H)*i*i+b*(2-H)*o*o
              +2*sqrt(2)*b*i*p+(pi+2*D/r)*p*p)
        if p:
            fd(W,T,dr)


def split_check(W,T):
    parts = [.25,.35,.4]
    split = W[:2]+[mul(W[2],p) for p in parts]
    close(loss(W,T),loss(split,T))
    h = [.3,-.6,.1]
    z = [[0,.4,.7],[0,-.8,.1],[0,.4,-.8]]
    D = [[.1,-.7,.3],[-.2,.9,.4],h]
    Ds = D[:2]+[add(mul(h,p),u) for p,u in zip(parts,z)]
    close(quadratic(split,T,Ds),quadratic(W,T,D)+sum(
        residual_hessian(W[2],W,T,u)/p for p,u in zip(parts,z)))
    flat = [[0]*3]*2+[[x,0,0] for x in [.2,-.5,.3]]
    close(quadratic(split,T,flat),0)
    fd(split,T,Ds)


def test(a):
    t = root(a)
    b = a*t
    E,R,r,s,h = scalar(a,t)
    T = [unit(-a),unit(0),unit(a)]
    W = [mul(unit(b),s),mul(unit(-b),s),[-r,0.,0.]]
    close(E,0)
    derivatives(a,t)
    assert 0<r<1 and s>0 and b<a and b+a<pi and loss(W,T)>0
    for g in grad(W,T):
        close(norm(g),0)
    # Off-root radial parameters, to test each force component separately.
    S,L = s*.96,r*1.07
    V = [mul(unit(b),S),mul(unit(-b),S),[-L,0.,0.]]
    D = S*sin(b)-sin(a)
    Q = (1-L)*sin(b)-2*D*cos(b)
    close(q(V[0],V,T),Q)
    F = [mul(g,-2*pi) for g in grad(V,T)]
    close(F[0][0],Q*cos(b)+pi-b+2*(pi-a)*cos(a)-2*(pi-b)*S*cos(b)+b*L)
    close(F[0][1],Q*sin(b)-2*b*D)
    B = lambda x: sin(x)-x*cos(x)
    close(-F[2][0],2*B(a)-2*S*B(b)-pi*L)
    close(F[2][1],0)
    if a>.3:
        blocks(a,t,W,T)
        split_check(W,T)
        for k in range(6):
            fd(W,T,[[sin(3*i+j+k*k+.4*k) for j in range(3)] for i in range(3)])
    print(f"{degrees(a):7.3f} {s:11.7f} {degrees(b):11.7f} {r:12.8g} {loss(W,T):12.6g}")


def circle_check():
    # Integrate directly over the active semicircle of x.
    n = 32768
    for g in [0.,.37,pi/2,2.4,pi]:
        x,y = unit(0),unit(g)
        F = force_term(x,y)
        fx = fy = 0.
        for j in range(n):
            t = pi*((j+.5)/n-.5)
            val = max(0.,cos(t-g))
            fx += val*cos(t)
            fy += val*sin(t)
        close(kernel(x,y),fx/n,3e-9)
        close(F[0],2*pi*fx/n,2e-8)
        close(F[1],2*pi*fy/n,2e-8)


def main():
    circle_check()
    for a in [0,1e-6]:
        t = root(a)
        _,R,r,s,h = scalar(a,t)
        close(t,4/5)
        close(R,58/(375*pi))
        close(s,1.5)
        close(h/s,1/3)
    for x,y in zip(scalar(A,.5),(0,A**-3,1,1,0)):
        close(x,y)
    close(loss([unit(A/2),unit(-A/2),unit(pi)],[unit(0),unit(A),unit(-A)]),0)
    print(" a(deg)           s      b(deg)            r         loss")
    for deg in [1,20.5,30,60,75,90,100,110,119,119.9,119.999]:
        test(radians(deg))
    print("floating checks passed")


if __name__ == '__main__':
    main()
