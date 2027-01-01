"""Finite checks for the proofs (asserts only; quotients of symmetric graphs are used where possible)."""
import numpy as np
def S(M,f,p):                      # M[u,v] = number of neighbours of u in class v (or weights); weighted p-mean
    F=np.broadcast_to(f,M.shape); lo=np.where(M>0,F,np.inf).min(1); hi=np.where(M>0,F,-np.inf).max(1)
    for _ in range(64):
        x=(lo+hi)/2; d=x[:,None]-F; s=(M*np.sign(d)*abs(d)**(p-1)).sum(1)
        lo=np.where(s<0,x,lo); hi=np.where(s<0,hi,x)
    return (lo+hi)/2
rng=np.random.default_rng(0)

# Theorem 1: anchored relaxation, and Theorem 2: the flow with rate |g|^eps, on random graphs and the directed cycle
def kappa_upper(M,p,f):            # kappa <= defect/osc for any profile
    return abs(S(M,f,p)-f).max()/np.ptp(f)
for p in (1.4,4.):
    n=12; A=np.triu(rng.random((n,n))<.15,1)*1.; A[np.arange(n-1),np.arange(1,n)]=1; A+=A.T
    f0=rng.random(n); f0=(f0-f0.min())/np.ptp(f0)
    for s in (10.,300.):
        x=f0.copy()
        for _ in range(int(12*s)): x=(f0+s*S(A,x,p))/(1+s)
        assert abs(x+s*(x-S(A,x,p))-f0).max()<1e-3*s**.5
        assert np.ptp(x)<=1/(s*kappa_upper(A,p,x))+1e-3       # osc J_s <= osc(f0)/(s kappa), with equality tested at J_s itself
def halve(M,p,f,eps,dt=.5,tmax=1e6):
    t=0;f=(f-f.min())/np.ptp(f)
    while np.ptp(f)>.5 and t<tmax: g=f-S(M,f,p); f=f-dt*np.sign(g)*abs(g)**(1+eps); t+=dt
    return t
res=[]
for N in (32,64,128):
    C=np.roll(np.eye(N),1,1); f=np.cos(2*np.pi*np.arange(N)/N); H=N/4.     # tent of osc 1 has defect 2/N; kappa=2/N
    eps=1/np.log(np.e*N); a,b=halve(C,2.,f,0),halve(C,2.,f,eps); res.append((a/N**2,b/(N*np.log(N))))
    assert b<=(2*N)**(1+eps)/eps
print("directed cycle: uniform/N^2, modified/(N log N)",np.round(res,3))
assert res[2][0]>.5*res[0][0] and res[2][1]<2*res[0][1]

# Theorem 3: abelian Cayley graphs, defect of Re(chi) <= k/t_rel
for p in (1.3,3.,8.):
    for N,gen in ((60,(1,7)),(97,(1,5,12)),(64,(3,32))):
        s=sorted({g%N for g in gen}|{-g%N for g in gen}); k=len(s); x=np.arange(N); M=np.zeros((N,N))
        for g in s: M[x,(x+g)%N]=1
        lam=np.array([np.mean([1-np.cos(2*np.pi*j*g/N) for g in s]) for j in range(1,N)]); j=1+lam.argmin()
        f=np.cos(2*np.pi*j*x/N); assert np.ptp(f)>=1.5-1e-9 and abs(S(M,f,p)-f).max()<=k*lam.min()+1e-9

# Corollary 4: boxes, p<2; profile of one coordinate, d-1 <= (flat neighbours) <= 2(d-1)
for p in (1.3,1.6):
    for d in (2,4):
        for L in (8,32,128):
            sl=np.minimum(np.arange(1,L),L-np.arange(1,L))**(1/(p-1))/L**(p/(p-1)); f=np.r_[0,np.cumsum(sl)]
            for m in (d-1,2*(d-1)):
                M=np.diag(np.ones(L-1),1); M=M+M.T+m*np.eye(L); g=abs(S(M,f,p)-f).max()/np.ptp(f)
                assert np.ptp(f)>2**(-p/(p-1))/4 and g*np.ptp(f)<=(1+1e-6)*L**(-p/(p-1))*(1/(d-1))**(1/(p-1))+1e-12

# Theorem 5: layered graph, p<2, one copy (z is class 0 with value 0)
def graph(L,p):
    b=1/(p-1);N=L*L;d=int(np.ceil(L**p-1e-9));J=int(np.ceil(L**b-1e-9));r=int(np.ceil(L**(p-1)-1e-9))
    K=J+4;M=np.zeros((K,K)) # 0:z 1:V0 2..J+1:V1..VJ J+2:R1 J+3:R2
    size=np.array([1,6*L*N]+[N]*J+[N,r*N])
    M[1,0]=1;M[1,2]=d;M[2,1]=6*L*d
    for i in range(2,J+2): M[i,0]=1
    for i in range(2,J+1): M[i,i+1]=M[i+1,i]=N
    M[J+1,J+2]=M[J+2,J+1]=N;M[J+2,J+3]=r*N;M[J+3,J+2]=N
    M[0]=size*M[:,0]
    return M,size,N,J,r
out=[]
for p in (1.5,1.7):
    b=1/(p-1);q=p*b
    for L in ((2,4,8) if p==1.5 else (4,8,16)):
        M,size,N,J,r=graph(L,p); assert np.allclose(size[:,None]*M,(size[:,None]*M).T)
        rho=r**b;s=1+2*rho;Y=1+(6*L**p)**b
        w=np.r_[0,Y,Y+2+s*np.arange(J),0,0];w[-2]=w[-3]+s;w[-1]=w[-2]+1
        assert ((w-S(M,w,p))[1:]>=1-1e-6*Y).all()                      # supersolution
        f=np.r_[0,np.ones(J+3)];x=S(M,f,p);x[0]=0
        D=((M*abs(f[:,None]-f)**p).sum(1)-(M*abs(x[:,None]-f)**p).sum(1));D[0]=0
        lam=(size*D).sum()/size[1:J+2].sum()
        assert lam<=8*p*L**(-2*b)
        t=0;g=f.copy();dt=.5                                           # antisymmetric flow: z stays at 0
        while g.max()>.5: x=S(M,g,p);x[0]=0;g=g+dt*(x-g);t+=dt
        out.append((p,L,lam*L**(2*b),w.max()/L**q,t/L**q,t*lam)); assert t<=6*w.max()
print("p, L, lambda quotient*L^{2/(p-1)}, max w/L^q, halving/L^q, halving*lambda quotient\n",np.round(out,4))
for p in (1.5,1.7):
    c=[o[5] for o in out if o[0]==p]; assert c[0]>c[1]>c[2]
print("ok")
