"""Deterministic, single-thread checks of the formulas in PROOF.md."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS","NUMEXPR_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[key] = "1"
from itertools import product
import numpy as np
from numpy.linalg import norm, eigvalsh, matrix_rank, svd
from scipy.integrate import solve_ivp

rng = np.random.default_rng(337)
def close(a,b,tol=2e-9):
    np.testing.assert_allclose(a,b,rtol=tol,atol=tol)

def chain(x):
    p = x[...,0,:,:]
    for i in range(1,5):
        p = x[...,i,:,:] @ p
    return p

def phi(a):
    return np.trace(chain(a),axis1=-2,axis2=-1)

E20 = np.eye(20).reshape(20,5,2,2)
E45 = np.eye(45).reshape(45,5,3,3)

def B(a):
    # Direct bilinear insertion in distinct slots, allowing batch dimensions.
    out = np.zeros(a.shape[:-3]+(20,20),dtype=a.dtype)
    for i in range(5):
        for j in range(i):
            r,t = slice(4*i,4*i+4), slice(4*j,4*j+4)
            terms = [a[...,k,:,:][...,None,None,:,:] for k in range(5)]
            terms[i],terms[j] = E20[r,None,i],E20[None,t,j]
            v = terms[0]
            for z in terms[1:]:
                v = z @ v
            out[...,r,t] = np.trace(v,axis1=-2,axis2=-1)
            out[...,t,r] = out[...,r,t].swapaxes(-1,-2)
    return out

def rank(x):
    return matrix_rank(x,tol=1e-8)

def orbit(q):
    return (E20@q - q@np.roll(E20,1,axis=1)).reshape(20,20).T

def radical(q):
    return (B(q+1e-20j*E20).imag/1e-20).reshape(20,-1).T

def check_supports():
    # Normal form R,F,C in that order. Each arrow maps final r to first r.
    counts = {}
    supports = set()
    for r in product(range(3), repeat=5):
        if any(r[i]+r[i-1]>2 for i in range(5)): continue
        if any(r[i]+r[i-1]==0 for i in range(1,5)): continue
        q = np.zeros((5,2,2))
        for i,k in enumerate(r):
            if k: q[i,:k,2-k:] = np.eye(k)
        assert not B(q).any()
        supports.add(tuple(i+1 for i,k in enumerate(r) if k))
        if sum(k>0 for k in r)==2:
            assert r[1] and r[3]
            continue
        case = ("A" if min(r) else "B" if r.count(0)==1 else
                "D" if r[0]==r[4]==0 else "C2" if max(r)==2 else "C1")
        target = dict(A=(1,1,1,1,1),B=(1,1,1,1,0),C1=(1,1,0,1,0),
                      C2=(1,1,0,2,0),D=(0,1,1,1,0))[case]
        shift = next(j for j in range(5) if tuple(np.roll(r,j))==target)
        q = np.roll(q,shift,axis=0)
        R,O = radical(q),orbit(q)
        close(R@O,0)
        # Blocks in the Rule 2 gauge, indices here zero-based.
        cells = dict(A=[],B=[(2,0,0),(4,0,1)], C2=[],
                     C1=[(2,0,0),(2,0,1),(3,1,0),(4,0,1),(4,1,1)],
                     D=[(0,0,0),(0,0,1),(1,1,0),(3,1,0),(4,0,1),
                        (4,1,1),(2,0,0),(3,0,0)])[case]
        C = np.eye(20)[:,[4*i+2*j+k for i,j,k in cells]]
        close(R@C,0)
        assert rank(np.column_stack((O,C)))==rank(O)+len(cells)==20-rank(R)
        counts[case] = counts.get(case,0)+1
        def grade(lam,skip=()):
            lam = np.array(lam)
            wt = lam[:,:,None]-np.roll(lam,1,axis=0)[:,None,:]
            close(wt*q,0)
            for i,cell in enumerate(cells):
                if i not in skip: assert wt[cell]==1
        if case=="B": grade([[0,0],[0,1],[1,0],[0,0],[1,0]])
        if case=="C1": grade([[3,0],[0,0],[1,0],[0,2],[3,3]])
        if case=="D":
            for j,skip in enumerate([[0,1],[2],[3],[4,5]]):
                a,b,c,d = [(i-j-1)%4 for i in range(4)]
                grade([[b,c-1],[c-1,c],[c,c+1],[c+1,d],[a,a]],skip)
    assert len(supports)==13 and counts==dict(A=1,B=5,C1=5,C2=5,D=1)
    print("support patterns",len(supports), "rank patterns A-D",counts)

M = np.diag([1.5,1.,.75])
def grad(w):
    # Physical Euclidean gradient.
    p = [np.eye(3)]
    for wi in w: p.append(wi@p[-1])
    v = p[-1]-M
    g = np.empty_like(w)
    for i in reversed(range(5)):
        g[i] = v@p[i].T
        v = w[i].T@v
    return g

def loss(w):
    return ((chain(w)-M)**2).sum()/2

def jac(fn,w):
    return np.array([fn(w+1e-20j*e).imag.ravel()/1e-20 for e in E45]).T

def hess(w):
    H = jac(grad,w)
    close(H,H.T)
    # Independent trace via diagonal blocks of the squared product Jacobian.
    close(np.trace(H),norm(jac(chain,w))**2)
    return H

def chart(w,check=False):
    p = np.eye(3)
    X = []
    for z in w:
        gamma = p[1:,:1]/p[0,0]
        beta = z[:1,1:]/z[0,0]
        S = z[1:,1:]-z[1:,:1]@beta
        X.append(S@np.linalg.inv(np.eye(2)+gamma@beta))
        p = z@p
    X = np.array(X)
    T = M[1:,1:]
    psi = chain(X)
    a = X.copy()
    a[0] = X[0]@(T-psi/2).T
    u = np.r_[p[0,0]-M[0,0],p[0,1:],p[1:,0]]
    if check:
        w0 = p[1:,:1]@p[:1,1:]/p[0,0]
        close(p[1:,1:],psi+w0)
        # Explicit analytic completion of the square in the two cross blocks.
        P = np.eye(5)
        P[3:,1:3] = -(T-psi-w0/2)/p[0,0]
        P[1:3,3:] = P[3:,1:3].T
        vals,Z = np.linalg.eigh(P)
        assert vals.min()>0
        b = Z@(np.sqrt(vals)*(Z.T@u))
        close(loss(w)-norm(T)**2/2,b@b/2-phi(a),1e-12)
    return np.r_[u,a.ravel()]

def point(middle,tilt=True):
    w = np.zeros((5,3,3))
    w[:,0,0] = [1,1,1,1,M[0,0]]
    w[1,1,1] = w[3,1,1] = 1
    w[2,2,2] = middle
    if tilt:
        w[1:,0,1:] = rng.normal(size=(4,2))*.4
        w[:4,0,0] = rng.uniform(.87,1.12,4)
        w[4,0,0] = M[0,0]/w[:4,0,0].prod()
    return w

def physical(q):
    close(grad(q),0)
    H = hess(q)
    j = jac(chart,q)
    u,A = j[:5],j[5:]
    P = np.eye(5)
    P[3:,1:3] = P[1:3,3:] = -M[1:,1:]/M[0,0]
    Q = chart(q)[5:].reshape(5,2,2)
    close(H,u.T@P@u-A.T@B(Q)@A)
    assert rank(H)==5 and rank(j)==25
    K = svd(u,full_matrices=True)[2][5:].T
    close(H@K,0)
    U = A@K
    G = U@U.T
    close(G[:4,4:],0)
    close(G[16:,:16],0)
    return K,U

def check_chart():
    for _ in range(6):
        for m in (0,1):
            q = point(m)
            physical(q)
            chart(q+.045*rng.normal(size=q.shape),True)
    a = rng.normal(size=(5,2,2))
    H = B(a)
    close(H,H.T)
    close(np.trace(H),0)
    # Recover all 400 entries independently by exact multilinear differencing.
    vals = phi(a+E20[:,None]+E20[None,:])
    one = phi(a+E20)
    close(H,vals-one[:,None]-one[None,:]+phi(a))
    w = rng.normal(size=(5,3,3))*.45
    H = hess(w)
    for _ in range(4):
        z = rng.normal(size=w.shape)
        def second(t): return (loss(w+t*z)+loss(w-t*z)-2*loss(w))/t**2
        close(z.ravel()@H@z.ravel(),(4*second(.001)-second(.002))/3,1e-7)
    print("chart, physical and arrow Hessians, traces, endpoint blocks passed")

def slow(w):
    return eigvalsh(hess(w))[:40]

def check_tilt():
    # A radical direction with nonzero trace coefficient. Test the Taylor
    # coefficient on a curve with u=0, without assuming this is a flow.
    q = point(1)
    q[1:,0,2] = [.4,.45,.5,.55]
    for sign in (-1,1):
        K,U = physical(q)
        y = np.zeros(20)
        y[[2,7,15,17]] = [1.,.8,1.1,sign]
        v = (K@np.linalg.lstsq(U,y,rcond=None)[0]).reshape(q.shape)
        Q = chart(q)[5:].reshape(5,2,2)
        close(radical(Q)@y,0)
        a,b,c = U[7]@U[7],U[15]@U[15],U[7]@U[15]
        assert 1e-6<abs(c)<np.sqrt(a*b)
        k = -sign
        top = eigvalsh(k*(np.outer(U[7],U[15])+np.outer(U[15],U[7])))[-1]
        close(top,k*c+abs(k)*np.sqrt(a*b))
        assert top>2*k*c
        right = np.linalg.pinv(jac(chart,q)[:5])
        def sample(t):
            w = q+t*v
            for _ in range(3):
                w -= (right@chart(w)[:5]).reshape(q.shape)
            close(chart(w)[:5],0)
            return np.array([slow(w).sum()/t**2,
                             -phi(chart(w)[5:].reshape(5,2,2))/t**4])
        def avg(t): return (sample(t)+sample(-t))/2
        tr,p4 = (4*avg(.001)-avg(.002))/3
        close([tr,p4],[2*k*c,k*y[7]*y[15]],2e-7)
        print("tilted c*, predicted trace, measured trace",c,2*k*c,tr)

def rhs(t,x):
    return -grad(x.reshape(5,3,3)).ravel()

def conserved(w):
    return w[1:].transpose(0,2,1)@w[1:]-w[:-1]@w[:-1].transpose(0,2,1)

def flow(w,T,label,method="DOP853"):
    sol = solve_ivp(rhs,(0,T),w.ravel(),method=method,rtol=2e-9,atol=2e-11)
    assert sol.success
    ws = sol.y.T.reshape(-1,5,3,3)
    losses = np.array([loss(z) for z in ws])
    assert losses[-1]<losses[0] and np.diff(losses).max()<2e-10
    for z in ws[::max(1,len(ws)//10)]:
        close(conserved(z),conserved(w),1e-7)
    close(conserved(ws[-1]),conserved(w),1e-7)
    print(label,"T",T,"loss %.9g -> %.9g"%(losses[0],losses[-1]),
          "last singular values",svd(chain(ws[-1]),compute_uv=False))
    return ws[-1]

def check_limit():
    # Exact invariant diagonal family. Third product = -r^4 sqrt(1+r^2).
    # All other errors are zero or carried by three zero factors.
    q = point(1,False)
    K,U = physical(q)
    def path(r):
        w = q.copy()
        w[:,2,2] = [-r,r,np.sqrt(1+r*r),r,r]
        return w
    V = np.zeros_like(q)
    V[:,2,2] = [-.5,.5,0,.5,.5]
    close(K@K.T@V.ravel(),V.ravel())
    v = K.T@V.ravel()
    y = (U@v).reshape(5,2,2)
    A,J = y[0,1,:],y[4,:,1]
    d,f = y[1,1,1],y[3,1,1]
    D,F = U[7],U[15]
    a,b,c = D@D,F@F,D@F
    k = -A@J
    lam = 4*k*d*f
    close([k,lam,d,f,a,b,c],[.1875,.1875,.5,.5,1,1,0])
    close([lam*d,lam*f],[k*(a*f+c*d),k*(c*f+b*d)])
    close(lam,k*c+abs(k)*np.sqrt(a*b))
    assert lam>max(0,2*k*c)
    # Check the whole quartic derivative, via a complex-step in arrow space.
    Q = chart(q)[5:].reshape(5,2,2)
    Y = y+1e-20j*E20
    quart = -(phi(Q+Y)+phi(Q-Y)-2*phi(Q))/2  # degree two vanishes
    close(U.T@(quart.imag/1e-20),lam*v)
    for r in (.08,.02,.005):
        w = path(r)
        s = norm(w-q)
        dr = -r**3*np.sqrt(1+r*r)*(M[2,2]+r**4*np.sqrt(1+r*r))
        tangent = 2*V
        tangent[2,2,2] = r/np.sqrt(1+r*r)
        close(-grad(w),dr*tangent)
        ev = slow(w)
        assert ev[0]<-.01*s*s
        assert abs(ev.sum()/s**2-2*k*c)<5*s
        close((loss(w)-loss(q))/s**4,lam/4,2*r**2)
    T = 1e5
    # Implicit integration for the stiff full system on the invariant family.
    end = flow(path(.12),T,"invariant","Radau")
    close(end,path(end[1,2,2]),2e-7)
    ratio = norm(end-q)*np.sqrt(2*lam*T)
    assert abs(ratio-1)<.003
    print("limit k lambda c* rate ratio",k,lam,c,ratio)

def check_flows():
    for _ in range(3):
        end = flow(rng.normal(size=(5,3,3))*.45,30,"random")
        if loss(end)>1e-10:
            flow(end,300,"random continuation","Radau")
    for m in (0,1):
        end = flow(point(m)+rng.normal(size=(5,3,3))*.045,30,"near "+str(m))
        end = flow(end,10000,"near continuation "+str(m),"Radau")
        if loss(end)>1e-8:
            flow(end,1e6,"long plateau "+str(m),"Radau")

def check_slice():
    # Transport 40 tangent vectors and integrate the exact compression trace.
    q = point(1)
    E,_ = physical(q)
    w0 = q+.002*rng.normal(size=q.shape)
    def transport(t,z):
        w = z[:45].reshape(q.shape)
        X = z[45:-1].reshape(45,40)
        H = jac(grad,w)
        dX = -H@X
        rate = np.trace(np.linalg.solve(X.T@X,X.T@dX))
        return np.r_[-grad(w).ravel(),dX.ravel(),rate]
    sol = solve_ivp(transport,(0,.4),np.r_[w0.ravel(),E.ravel(),0.],
                    method="DOP853",rtol=1e-8,atol=1e-10)
    assert sol.success
    for z in sol.y.T:
        H = hess(z[:45].reshape(q.shape))
        X = z[45:-1].reshape(45,40)
        P = E.T@X
        slope = (X-E@P)@np.linalg.inv(P)
        assert norm(slope,2)<.1
        def logdet(A):
            sig = svd(A,compute_uv=False)
            assert .5 < sig.min() <= sig.max() < 2
            return np.log(sig).sum()
        close(logdet(X.T@X)/2,z[-1],1e-8)
        close(logdet(P)+logdet(np.eye(40)+slope.T@slope)/2,z[-1],1e-8)
        vals,R = np.linalg.eigh(H)
        Z = R.T@X
        Bm = Z[40:]@np.linalg.inv(Z[:40])
        tr = np.trace(np.linalg.solve(X.T@X,X.T@H@X))
        assert abs(tr-vals[:40].sum())<=2*norm(H,2)*norm(Bm)**2+1e-11
    print("slice determinant and compression passed")

if __name__=="__main__":
    check_supports()
    check_chart()
    check_tilt()
    check_limit()
    check_flows()
    check_slice()

