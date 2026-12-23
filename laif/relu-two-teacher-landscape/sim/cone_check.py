"""Run with Python 3 and mpmath. All search arithmetic uses 60 decimal digits."""
import random
from collections import Counter
import mpmath as mp

mp.mp.dps = 60
M, pi = mp.mpf, +mp.pi
tol = M('1e-44')


def kernel(x):
    if abs(x) > pi:
        x -= 2*pi*mp.nint(x/(2*pi))
    c, s = mp.cos_sin(x)
    h = (pi-abs(x))/pi
    return h*c+abs(s)/pi, -h*s, abs(s)/pi-h*c


def system(T, t, r):
    # Half of the gradient and Jacobian below give the derivatives of L,
    # after multiplying the angular equations by the corresponding lengths.
    n = len(t)
    f, J = mp.matrix(2*n, 1), mp.matrix(2*n)
    for i, x in enumerate(t):
        for y, p in T:
            k, d, h = kernel(x-y)
            f[i] -= p*k
            f[n+i] -= p*d
            J[n+i,n+i] -= p*h
        for j in range(i+1):
            k, d, h = kernel(x-t[j]) if i != j else (1, 0, -1)
            J[i,j] = J[j,i] = k
            if i != j:
                J[i,n+j], J[j,n+i] = -d*r[j], d*r[i]
                J[n+i,j], J[n+j,i] = d, -d
                J[n+i,n+j], J[n+j,n+i] = -h*r[j], -h*r[i]
                J[n+i,n+i] += h*r[j]
                J[n+j,n+j] += h*r[i]
    for i in range(n):
        for j in range(n):
            f[i] += r[j]*J[i,j]
            f[n+i] += r[j]*J[n+i,j]
        J[i,n+i] = f[n+i]
    return f, J


def loss(T, t, r):
    pairs = T+list(zip(t, [-p for p in r]))
    return sum(p*q*kernel(x-y)[0] for x,p in pairs for y,q in pairs)/4


def scaled_solve(J, f, scales):
    # Equilibrate the equations in the scaled coordinates.
    B = J*mp.diag(scales)
    for i in range(len(f)):
        w = max(abs(B[i,j]) for j in range(len(f)))
        f[i] /= w
        for j in range(len(f)):
            B[i,j] /= w
    return [v*s for v,s in zip(mp.lu_solve(B, -f), scales)]


def newton(T, a, t, r, scales, pin=False, feasible=None):
    n = len(r)
    assert scales[n] == a
    for it in range(28):
        if feasible is not None and min(r)>0:
            feasible[:] = t
        f, J = system(T, t, r)
        if pin:
            f, J = f[:-1,:], J[:-1,:-1]
        step = scaled_solve(J, f, scales[:len(f)])
        size = max(abs(d/s) for d,s in zip(step, scales))
        if size < tol:
            assert max(map(abs, f)) < M('1e-40')
            return t, r
        if size > 2000:
            break
        if pin:
            step.append(0)
        r = [x+d for x,d in zip(r,step[:n])]
        t = [x+d for x,d in zip(t,step[n:])]
    raise ArithmeticError("Newton")


def classify(T, a, t, r, copies):
    # copies lists the indices of extra coincident rows, with multiplicity.
    f, J = system(T, t, r)
    assert max(map(abs, f)) < M('1e-38') and min(r) > 0
    l = loss(T, t, r)
    if abs(l) < M('1e-48'):
        return 'exact'
    assert l > 0
    n = len(t)
    H = mp.diag([1]*n+r)*J
    assert mp.norm(H-H.T) < M('1e-37')
    if min(mp.eigsy((H+H.T)/2, eigvals_only=True)) < -tol:
        return 'saddle'
    for i in copies:
        q = sum(p*abs(mp.sin(x-t[i])) for x,p in T)
        q -= sum(p*abs(mp.sin(x-t[i])) for x,p in zip(t,r))
        if q > tol:
            return 'saddle'
        if q >= -tol:
            return 'unresolved'
    if min(mp.eigsy((H+H.T)/2, eigvals_only=True)) > tol:
        return 'minimum'
    return 'unresolved'


def sym(a, rho):
    return [(-a, M(1)/rho), (M(0), M(1)), (a, M(1)/rho)]


def seed(T, a, u, z, finite=False):
    P, R = T[0][1], T[2][1]
    w = 1-u
    L = (T[2][0]-T[0][0])/(1+u*w*w/P+w*u*u/R)
    mid = T[1][0]
    t = [mid-u*L, mid+w*L, z if finite else pi+mid+(z-u)*L]
    b = a*a if finite else a**3
    r = [P+w*w*(1+2*u), R+u*u*(1+2*w), b/10]
    return t, r, [1,1,b,a,a,1 if finite else a]


def relative(t):
    return -t[0]/(t[1]-t[0])


def boundary():
    for a in map(M, ['0.05','0.02','0.01']):
        T = sym(a, 4)
        scale = mp.sqrt(a/(4*pi))
        for sign in (-1, 1):
            u = M('.5')+sign*scale
            t,r = newton(T,a,*seed(T,a,u,M('.5')-sign*scale))
            assert classify(T,a,t,r,[2]) == 'minimum'
            assert abs(relative(t)-u) < scale/10
            print('four',a,mp.nstr(relative(t),45),mp.nstr(u,18))
        rho = (2+4*mp.sqrt(7))/3
        T = sym(a,rho)
        u = (1-mp.sqrt(1-4/rho))/2
        z = 1-(1-u)/(3-2*u)
        t0,r0,sc = seed(T,a,u,z)

        def profile(x):
            t,r = newton(T,a,t0[:2]+[pi+a*x],r0,sc,True)
            f,J = system(T,t,r)
            # Derivative of twice residual correlation and its total derivative
            # along the five solved equations.
            slope = -(J[5,5]-(J[5,:5]*mp.lu_solve(J[:5,:5],J[:5,5:]))[0])
            assert min(r)>0
            den = (t0[1]-t0[0])**2*u**2*(1-u)**2/pi
            return -f[5]/den,slope*a/den,relative(t)
        x0 = (t0[2]-pi)/a
        x = mp.findroot(lambda x: profile(x)[1], (x0-M('.02'),x0+M('.02')),tol=tol)
        low, slope, tau = profile(x)
        assert abs(slope)<M('1e-38') and low>0 and tau<u
        for j in (-10,-4,-1,1,4,10):
            val, der, _ = profile(x+j*M('.006'))
            assert der*j>0 and val>low
        # Report in the normalization of (12) at the raw minimum.
        t,_ = newton(T,a,t0[:2]+[pi+a*x],r0,sc,True)
        low *= ((t0[1]-t0[0])*u*(1-u)/((t[1]-t[0])*tau*(1-tau)))**2
        print('threshold',a,mp.nstr(tau,20),mp.nstr(low,45))


def examples():
    a = M('.002')
    T = [(-a*21/85,M(32)/75),(M(0),M(1)),(a*64/85,M(21)/475)]
    for sign, expected in [(-1,'minimum'), (1,'saddle')]:
        u = M('.2')+sign*mp.sqrt(a)/20
        t,r = newton(T,a,*seed(T,a,u,M('.55')))
        assert classify(T,a,t,r,[2]) == expected
        assert (relative(t)-M('.2'))*sign>0
        print('fold', expected, mp.nstr(relative(t),45))
    T = sym(a,100)
    u = (1-mp.sqrt(M('.96')))/2
    t,r = newton(T,a,*seed(T,a,u,M('1.77'),True))
    assert classify(T,a,t,r,[]) == 'minimum'
    assert classify(T,a,t,r,[2]) == 'saddle'
    print('finite', mp.nstr(t[2],45))


def fit(T, t):
    # Solve non-negative least squares by adding the most violated direction.
    n = len(t)
    K = mp.matrix([[kernel(x-y)[0] for x in t] for y in t])
    c = mp.matrix([sum(p*kernel(x-y)[0] for y,p in T) for x in t])
    active, r = [], mp.matrix(n,1)
    for it in range(40):
        g = c-K*r
        i = max(range(n),key=lambda j:g[j])
        if g[i] < M('1e-54'):
            return [t[j] for j in active], [r[j] for j in active], mp.fdot(c,r)
        active.append(i)
        while True:
            B = mp.matrix([[K[j,k] for k in active] for j in active])
            z = mp.lu_solve(B,mp.matrix([c[j] for j in active]))
            neg = [(r[j]/(r[j]-v),j) for j,v in zip(active,z) if v<=0]
            if not neg:
                for j,v in zip(active,z):
                    r[j] = v
                break
            alpha, i = min(neg)
            for j,v in zip(active,z):
                r[j] += alpha*(v-r[j])
            r[i] = 0
            active.remove(i)
    raise ArithmeticError('NNLS')


def descend(T, a, t, width):
    t,r,val = fit(T,t)
    teachers = [y for y,p in T]
    goal = sum(p*q*kernel(x-y)[0] for x,p in T for y,q in T)
    for it in range(60):
        if goal-val < M('1e-41'):
            assert abs(loss(T,t,r)) < M('1e-40')
            return 'exact'
        n = len(t)
        if n < width:
            # At a zero row activate the teacher with highest correlation.
            scores = [sum(p*kernel(x-y)[0] for y,p in T)
                      -sum(p*kernel(x-y)[0] for y,p in zip(t,r)) for x in teachers]
            i = max(range(3),key=scores.__getitem__)
            if scores[i] > M('1e-50'):
                t,r,val = fit(T,t+[teachers[i]])
                continue
        f,J = system(T,t,r)
        if max(map(abs,f)) < M('1e-38'):
            return classify(T,a,t,r,[])
        # Gauss-Newton on the active rays. Columns correspond to radial and
        # tangential displacements. Use K'' only on different gates.
        A = J[:,:n]
        H = mp.matrix(2*n)
        H[:,:n] = A
        H[:n,n:] = A[n:,:].T
        for i in range(n):
            for j in range(n):
                H[n+i,n+j] = -kernel(t[i]-t[j])[2]
        step = scaled_solve(H,f,[1]*n+[a]*n)
        dt = [d/p for d,p in zip(step[n:],r)]
        fac = min(1,1/max(map(abs,dt)))
        for trial in range(24):
            u,v,new = fit(T,[x+fac*d for x,d in zip(t,dt)])
            if new > val:
                t,r,val = u,v,new
                break
            fac /= 2
        else:
            break
    return 'unresolved'


def data(rng):
    for rho in map(M,['4.3','5','8']):
        v = mp.sqrt(1-4/rho)
        yield str(rho), 1/rho, 1/rho, M('.5'), [(1-v)/2,M('.5'),(1+v)/2]
    # Generate asymmetric data with a single real cubic root, away from
    # both median boundaries. Check the quadratic quotient explicitly.
    count = 0
    while count<4:
        P,R = [M(rng.randrange(50,1500))/1000 for _ in range(2)]
        u = M(rng.randrange(15,86))/100
        w = 1-u
        A,B = w*w/P,u*u/R
        t = u*(1+A)/(1+u*A+w*B)
        c = (1-t)/P+t/R
        b = -2*(1-t)/P-t/R+u*c
        if b*b >= 4*c*t/u or -2/(1+2*u)-M('.2') < A-B < 2/(1+2*w)+M('.2'):
            continue
        assert 1+(w-u)*(A-B)-A*B>0
        count += 1
        yield 'random'+str(count),P,R,t,[u]


def search():
    rng = random.Random(731)
    def jitter():
        return M(rng.randrange(-10000,10001))/10000
    total = Counter()
    for name,P,R,tau,roots in data(rng):
        print(name,mp.nstr([P,R,tau,roots],9),flush=True)
        for a in map(M,['0.05','0.02']):
            T = [(-2*a*tau,P),(M(0),M(1)),(2*a*(1-tau),R)]
            for width in (4,5):
                stops = Counter()
                for j in range(36):
                    u = roots[(j//2)%len(roots)]
                    if 12<=j<18:
                        u = M('.5')+jitter()/40
                    finite = j%2
                    z = ((pi/2+jitter()/3)*(-1 if j%4==1 else 1)
                         if finite else M('.5')+jitter()*M('.6'))
                    t,r,s = seed(T,a,u,z,finite)
                    t[:2] = [x+a*jitter()/50 for x in t[:2]]
                    if j<12:
                        # Keep coincident copies during Newton, then test
                        # the curvature of the full configuration.
                        feasible = t[:]
                        try:
                            x,p = newton(T,a,t,r,s,feasible=feasible)
                            if min(p)>0:
                                ans = classify(T,a,x,p,[2]*(width-3))
                                if ans!='unresolved':
                                    stops['split '+ans]+=1
                                    continue
                        except (ArithmeticError,ValueError):
                            pass
                        t = feasible
                    else:
                        t += [a*jitter()*2 for _ in range(width-3)]
                        if j>=18:
                            t[-1] = pi+a*jitter() if finite else pi/2+jitter()/4
                        if j>=24:
                            t[3:] = [(pi+a*jitter()/3 if j<30 else t[2]+a*jitter()/15)
                                     for _ in range(width-3)]
                    try:
                        ans = descend(T,a,t,width)
                    except (ArithmeticError,ValueError) as err:
                        print('exception',err)
                        ans = 'unresolved'
                    if ans=='unresolved':
                        print('unresolved',name,a,width,j,mp.nstr(t,8))
                    stops[('fallback ' if j<12 else 'full ')+ans]+=1
                print(a,width,dict(stops),flush=True)
                total.update(stops)
    print(total)
    assert sum(total.values())==7*2*2*36
    assert all(key.endswith(('exact','saddle')) for key in total)


if __name__ == '__main__':
    boundary()
    examples()
    search()
