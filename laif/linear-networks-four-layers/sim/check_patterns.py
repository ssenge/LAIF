"""Description of the critical points against the eigenvalues of the full Hessian, for every rank pattern. Arguments: indices 0 to 9 of the width patterns."""
from check_chart import *
import itertools as it
import sys
from numpy.linalg import eigvalsh
def grid(maxima):
    return it.product(*(range(v+1) for v in maxima))
def patterns(d,m,r):
    n,a,b,c,o=[x-r for x in d]
    v=[m,a,b,c]
    for ranks in grid([min(v[i],v[(i+1)%4]) for i in range(4)]):
        # t[i] counts chains through vertex i
        lo=[max(0,ranks[i-1]+ranks[i]-v[i]) for i in range(4)]
        hi=[min(ranks[i-1],ranks[i]) for i in range(4)]
        for t in it.product(*(range(x,y+1) for x,y in zip(lo,hi))):
            if any(t[i]+t[(i+1)%4]>ranks[i] for i in range(4)): continue
            for p,h in grid([min(a,n-m),min(c,o-m)]):
                for f in range(max(0,p-a+t[2]),min(p,t[2],c-h)+1):
                    yield ranks,t,p,h,f
def gauge(n): return unit(n)@np.diag(.8+.4*rng.random(n))@unit(n)
def make(d,m,r,D,pat):
    ranks,t,p,h,f=pat
    n,a,b,c,o=[x-r for x in d]
    v=[m,a,b,c]
    arrows=[]
    for i,k in enumerate(ranks):
        Z=np.zeros((v[(i+1)%4],v[i]))
        l=t[i]
        Z[k-l:k,:l]=np.eye(l)
        Z[:k-l,ranks[i-1]:ranks[i-1]+k-l]=np.eye(k-l)
        arrows.append(Z)
    A,B,C,J=arrows
    if t[2]:
        _,_,vt=np.linalg.svd(C@B)
    else: vt=np.eye(a)
    P0=np.column_stack([vt[:f].T,vt[t[2]:t[2]+p-f].T])
    P=P0@gauge(p)@gauge(n-m)[:p]
    if f:
        left=np.linalg.svd(C@B@P)[0][:,f:]
    else: left=np.eye(c)
    H=gauge(o-m)[:,:h]@gauge(h)@unit(c-f)[:h]@left.T
    G=list(map(gauge,v))
    A,B,C,J=[G[(i+1)%4]@Z@inv(G[i]) for i,Z in enumerate(arrows)]
    A=A@inv(D)
    P=G[1]@P; H=H@inv(G[3])
    return [np.hstack([A,P]),B,C,np.vstack([J,H])],H,P
def inertia(W,M):
    # all first variations of all partial gradients in original weights
    N=sum(w.size for w in W)
    E=prod(W)-M
    ds=[z.reshape(N,*w.shape) for z,w in zip(np.split(np.eye(N),np.cumsum([w.size for w in W])[:-1],axis=1),W)]
    left=[np.eye(len(M))]; dl=[np.zeros((N,len(M),len(M)))]
    for w,z in reversed(list(zip(W,ds))):
        dl.append(dl[-1]@w+left[-1]@z)
        left.append(left[-1]@w)
    right=np.eye(M.shape[1]); dr=np.zeros((N,*right.shape))
    cols=[]
    for i,(w,z) in enumerate(zip(W,ds)):
        L=left[3-i]; dL=dl[3-i]
        test('gradient',L.T@E@right.T,0)
        cols.append((dL.transpose(0,2,1)@E@right.T+L.T@dl[-1]@right.T+L.T@E@dr.transpose(0,2,1)).reshape(N,-1))
        dr=z@right+w@dr; right=w@right
    H=np.hstack(cols)
    test('sym',H,H.T)
    vals=eigvalsh(H)
    return vals[0],sum(vals>1e-8)
def rank(Z): return np.linalg.matrix_rank(Z,tol=1e-8) if Z.size else 0
def run_case(d,rho):
    k=min(rho,*d)
    numbers=[0]*5
    split=[]
    for r in range(k+1):
        m=rho-r
        before=numbers.copy()
        for pat in patterns(d,m,r):
            if perf_counter()-t0>14: raise RuntimeError('time limit')
            R,t,p,h,f=pat
            good=not any(t) and R[0]*R[2]==R[1]*R[3]==0
            for kind in (['gap','tie','bad'] if m*r else ['gap']):
                D=np.diag(.7+.2*rng.random(m)) if kind=='gap' else np.eye(m)*(1 if kind=='tie' else 1.4)
                X,H,P=make(d,m,r,D,pat)
                M=diag(np.eye(r),diag(D,np.zeros((d[-1]-rho,d[0]-rho))))
                W=[diag(np.eye(r),x) for x in X]
                gs=[unit(d[0])]+[gauge(n) for n in d[1:4]]+[unit(d[-1])]
                W=[gs[i+1]@w@inv(gs[i]) for i,w in enumerate(W)]
                M=gs[-1]@M@gs[0].T
                val,pos=inertia(W,M)
                expected=kind!='bad' and (r==k or good)
                assert (val>=-1e-8)==expected,(d,r,pat,kind,val)
                if expected:
                    B,C=X[1:3]
                    hc,bp=rank(H@C),rank(B@P)
                    count=r*(d[0]+d[4]-r)-(r*m if kind=='tie' else 0)+hc*p+h*bp-hc*bp
                    assert r==k or pos==count,(d,r,pat,kind,pos,count)
                    numbers[0 if r<k else 1]+=1
                else: numbers[2 if kind!='bad' else 3]+=1
                if kind=='gap': numbers[4]+=1
        split.append(numbers[4]-before[4])
    print(d,rho,numbers,split,flush=True)
cases=[((1,1,1,1,1),1),((3,1,2,2,4),3),((4,2,1,2,3),3),((3,2,2,1,4),3),((2,2,2,2,3),2),((3,2,3,3,4),2),((4,3,3,2,3),2),((3,3,2,3,4),3),((3,2,2,2,3),0),((4,3,3,3,4),3)]
for i in sys.argv[1:]:run_case(*cases[int(i)])
print(errors,perf_counter()-t0)
