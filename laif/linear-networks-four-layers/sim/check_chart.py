"""Exact change of coordinates, energy identities and symmetry identities at random rectangular weights."""
import numpy as np
from numpy.linalg import inv, norm, qr
from time import perf_counter
t0=perf_counter()
rng=np.random.default_rng(332)
def rand(n,m): return rng.normal(size=(n,m))
def unit(n): return qr(rand(n,n))[0]
def prod(w): return w[3]@w[2]@w[1]@w[0]
def dot(x,y): return (x*y).sum()
errors={}
def test(name,x,y):
    err=norm(x-y)/max(1,norm(x),norm(y))
    assert err<1e-10,(name,err)
    errors[name]=max(err,errors.get(name,0))
def blocks(W,r):
    a=W[:r,:r]
    g=W[r:,:r]@inv(a)
    return a,inv(a)@W[:r,r:],g,W[r:,r:]-g@W[:r,r:]
def diag(a,b):
    return np.block([[a,np.zeros((len(a),b.shape[1]))],[np.zeros((len(b),a.shape[1])),b]])
def shear(b): return np.block([[np.eye(len(b)),b],[np.zeros(b.T.shape),np.eye(b.shape[1])]])
def run(d,r,rho,tie):
    n0,n1,n2,n3,n4=np.array(d)-r
    m=rho-r
    D=np.diag(np.ones(m) if tie else 0.6+rng.random(m)*0.3)
    T=diag(D,np.zeros((n4-m,n0-m)))
    L=np.eye(r)*(1 if tie else 1.2)
    M=diag(L,T)
    W=[]
    for i in range(4):
        Z=rand(d[i+1],d[i])*.21
        Z[:r,:r]=np.eye(r)+.06*rand(r,r)
        W.append(Z)
    F=prod(W)
    U=F[:r,:r]-L; V=F[:r,r:]; Y=F[r:,:r]
    if tie:
        # enforce slice by changing first upper shear
        change=np.zeros_like(V)
        change[:,:m]=-Y[:m].T-V[:,:m]
        W[0]=W[0]@shear(inv(L+U)@change)
        F=prod(W); V=F[:r,r:]
    a,b,c,z=map(list,zip(*(blocks(Z,r) for Z in W)))
    X=[z[0]]; pre=W[0]
    for i in range(1,4):
        g=blocks(pre,r)[2]
        X.append(z[i]@inv(np.eye(len(g))+g@b[i]))
        pre=W[i]@pre
    w=Y@inv(L+U)@V
    S=prod(X)
    test('F22',F[r:,r:],S+w)
    E=S+w-T
    loss=(dot(U,U)+dot(V,V)+dot(Y,Y)+dot(E,E))/2
    test('loss',loss,dot(F-M,F-M)/2)
    if tie:
        th=.2*rand(m,r)
        def rotate(n):
            B=np.zeros((n,n)); B[r:rho,:r]=th; B[:r,r:rho]=-th.T
            h,Q=np.linalg.eigh(1j*B)
            return ((Q*np.exp(-1j*h))@Q.conj().T).real
        out,inp=rotate(d[4]),rotate(d[0])
        test('tieTarget',out@M@inp.T,M)
        G=out@F@inp.T-M
        test('tieLoss',dot(G,G)/2,loss)
    # reconstruct from retained data
    a[3]=b[0]=c[3]=None
    z=[X[0]]; pre=np.vstack([np.eye(r),c[0]])
    for i in range(1,4):
        g=blocks(pre,r)[2]
        z.append(X[i]@(np.eye(len(g))+g@b[i]))
        if i<3: pre=shear(c[i].T).T@diag(a[i],z[i])@shear(b[i])@pre
    H=shear(b[3])@shear(c[2].T).T@diag(a[2],z[2])@shear(b[2])@shear(c[1].T).T@diag(a[1],z[1])@shear(b[1])@shear(c[0].T).T
    a[3]=(L+U)@inv(a[0])@inv(H[:r,:r])
    R=diag(a[3],z[3])@H@diag(a[0],z[0])
    b[0]=inv(L+U)@(V-R[:r,r:])
    c[3]=(Y-R[r:,:r])@inv(L+U)
    for i in range(4): test('inverse',shear(c[i].T).T@diag(a[i],z[i])@shear(b[i]),W[i])
    A,B,C,J=X
    def grad(B,C): return [(J@C@B).T@E,(J@C).T@E@A.T,J.T@E@(B@A).T,E@(C@B@A).T]
    g=grad(B,C)
    I=dot(E,S)
    for u,x in zip(g,X): test('Euler',dot(u,x),I)
    test('energy',loss-dot(T,T)/2,I-dot(S,S)/2+(dot(U,U)+dot(V,V)+dot(Y,Y)+dot(w,w))/2-dot(T,w))
    R=rand(n2,n2)
    Q=unit(n2)@np.diag(.6+rng.random(n2))
    BB=Q@B; CC=C@inv(Q)
    test('symmetry',CC@BB,C@B)
    gg=grad(BB,CC)
    for x,y in zip(gg,[g[0],inv(Q).T@g[1],g[2]@Q.T,g[3]]):test('covariance',x,y)
    test('7.1',dot(gg[1],R@BB),dot(gg[2],CC@R))
    test('pairing',dot(gg[1],BB),I)
    K=C@B
    test('8.2A',g[0][:,:m],-K.T@J[:m].T@D+K.T@J.T@J@K@A[:,:m]+(J@K).T@w[:,:m])
    test('8.2J',g[3][:m],-D@(K@A[:,:m]).T+J[:m]@K@A@A.T@K.T+w[:m]@(K@A).T)
    for v,x,p,h in [(g[0][:,m:],A[:,m:],S[:,m:],w[:,m:]),(g[3][m:],J[m:],S[m:],w[m:])]:
        test('8.3',dot(v,x),dot(p,p+h))
if __name__=='__main__':
    ties=0
    for i in range(240):
        d=list(map(int,rng.integers(1,9,5)))
        if d[0]==d[4]: d[4]+=1
        rho=int(rng.integers(min(d[0],d[4])+1))
        r=int(rng.integers(min(min(d),rho)+1))
        if i%4==0: d=[6,4,5,3,7];r=2;rho=5
        tie=0<r<rho and i%2==0
        ties+=tie
        run(d,r,rho,tie)
    print(ties, {k:float(v) for k,v in errors.items()},perf_counter()-t0)
