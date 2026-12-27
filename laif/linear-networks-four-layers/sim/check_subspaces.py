"""Hessian ranks for non-generic subspace positions, and the first-order construction of the middle symmetry."""
from check_patterns import *
def gen(n,k,p,t,orth):
    # rank p image meeting an (n-k)-dimensional kernel in dimension p-t
    return orth@diag(gauge(k)[:,:t],gauge(n-k)[:,:p-t])@gauge(p)
total=0
for d,rho in cases:
    num=0
    for r in range(min(*d,rho)):
        n,a,b,c,o=[x-r for x in d]
        m=rho-r
        D=np.diag(.6+.25*rng.random(m))
        for pat in patterns(d,m,r):
            R,t,p,h,f=pat
            if any(t) or R[0]*R[2] or R[1]*R[3]: continue
            (L,B,C,J),_,_=make(d,m,r,D,pat)
            V=np.linalg.svd(B)[2].T
            U=np.linalg.svd(C)[0]
            for bp in range(max(0,p-a+R[1]),min(p,R[1])+1):
                for hc in range(max(0,h-c+R[2]),min(h,R[2])+1):
                    P=gen(a,R[1],p,bp,V)@gauge(n-m)[:p]
                    H=(gen(c,R[2],h,hc,U)@gauge(o-m)[:h]).T
                    assert (rank(B@P),rank(H@C))==(bp,hc)
                    X=[np.hstack([L[:,:m],P]),B,C,np.vstack([J[:m],H])]
                    W=[diag(np.eye(r),x) for x in X]
                    gs=[unit(d[0])]+[gauge(u) for u in d[1:4]]+[unit(d[-1])]
                    W=[gs[i+1]@w@inv(gs[i]) for i,w in enumerate(W)]
                    M=gs[-1]@diag(np.eye(r),diag(D,np.zeros((o-m,n-m))))@gs[0].T
                    val,pos=inertia(W,M)
                    assert val>=-1e-8 and pos==r*(n+o+r)+p*hc+h*bp-hc*bp
                    num+=1
    print(d,num);total+=num
print('total',total,errors)
# middle gauge: explicit orthogonal blocks with free perturbations and orbit derivatives
for i in range(120):
    beta,gamma=i%3,(i//3)%3
    a,b,c=beta+2,beta+gamma+3,gamma+2
    B=np.eye(b,a); B[beta:]=0
    C=np.zeros((c,b)); C[:gamma,b-gamma:]=np.eye(gamma)
    S=slice(0,beta); F=slice(beta,b-gamma); T=slice(b-gamma,b)
    bf=rand(3,2); bf[-1]=0
    cf=rand(2,3)
    if i%2==0: cf[:,:2]=0
    x,y,z=rand(a,a),rand(b,b),rand(c,c)
    db=y@B-B@x; dc=z@C-C@y
    db[F,beta:]+=bf; dc[gamma:,F]+=cf
    test('U',C@db+dc@B,0)
    eta=np.zeros((b,b)); eta[:,S]=-db[:,:beta]; eta[T,F]=dc[:gamma,F]
    first=db+eta@B; second=dc-C@eta
    proj=np.zeros((b,b)); proj[S,S]=np.eye(beta); proj[F,F]=bf@np.linalg.pinv(bf)
    test('Rb',proj@first,first)
    test('cfbf',(dc@db)[gamma:,beta:],cf@bf)
    if i%2==0:
        test('cR',second@proj,0)
        test('CR',C@proj,0)
print(errors,perf_counter()-t0)
