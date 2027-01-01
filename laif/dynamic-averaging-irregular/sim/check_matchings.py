"""Checks for proofs/MATCHINGS.md: exact enumeration of the matching law on small graphs, then a simulation."""
import itertools, numpy as np
rng = np.random.default_rng(1)

def star(k): return k+1, [(0,i) for i in range(1,k+1)]
def spider(k): return 2*k+1, [(0,i) for i in range(1,k+1)]+[(i,i+k) for i in range(1,k+1)]
def lolli(k,l): return k+l, list(itertools.combinations(range(k),2))+[(i,i+1) for i in range(k-1,k+l-1)]
def path(n): return n, [(i,i+1) for i in range(n-1)]
def deg(n,E):
    d=np.zeros(n,int)
    for u,v in E: d[u]+=1; d[v]+=1
    return d
def marks(n,E,local):
    d=deg(n,E); D=d.max()
    return np.array([1-(1-1/(8*(d[u] if local else D)))*(1-1/(8*(d[v] if local else D))) for u,v in E])
def law(E,q):
    """exact law of the isolated marked edges"""
    k=len(E); adj=[sum(1<<j for j in range(k) if j!=i and set(E[i])&set(E[j])) for i in range(k)]; out={}
    for S in range(1<<k):
        pr=1.; M=0
        for i in range(k):
            if S>>i&1:
                pr*=q[i]
                if not S&adj[i]: M|=1<<i
            else: pr*=1-q[i]
        out[M]=out.get(M,0)+pr
    return out
def geom(n,E,p):
    B=np.zeros((len(E),n))
    for i,(u,v) in enumerate(E): B[i,u]=1; B[i,v]=-1
    L=B.T@(p[:,None]*B); P=np.linalg.pinv(L); dg=np.diag(P)
    R=dg[:,None]+dg[None]-2*P
    return B,L,P,R

def check(n,E,lw,iid):
    k=len(E); Ms=list(lw); pr=np.array([lw[M] for M in Ms]); assert abs(pr.sum()-1)<1e-9
    X=np.array([[M>>i&1 for i in range(k)] for M in Ms],float)
    p=pr@X; C=(X*pr[:,None]).T@X-np.outer(p,p)
    kap=np.linalg.eigvalsh(C/np.sqrt(np.outer(p,p)))[-1]
    if iid: assert kap<=6
    B,L,P,R=geom(n,E,p); Rm=R.max(); rs=max(R[u,v] for u,v in E); l2=np.linalg.eigvalsh(L)[1]
    assert rs>=1 and 2/(l2*Rm)<=n
    worst=[-9,-9]
    for _ in range(300):
        th=rng.normal(size=n)*(rng.random(n)<rng.choice([.3,1]))
        if rng.random()<.3: th=np.zeros(n); a,b=rng.choice(n,2,False); th[a]=1; th[b]=-1
        th-=th.mean()
        if abs(th).sum()<1e-9: continue
        th/=abs(th).sum(); beta=rng.choice([.1,.5,1]); sg=rng.choice([.01,.3,1,10,100])
        # Theorem B: admissible l1 norm, E exp(Y)<=1
        s=(1+kap)*sg*rs; t=th/(4*np.sqrt(1+s))*rng.choice([1,.3])
        phi=lambda y:(sg*np.einsum('...i,ij,...j',y,P,y)+(1.25+s)*(y**2).sum(-1))/beta
        d=B@t; At=t-beta/2*(X*d)@B
        Y=sg*(At**2).sum(1)+X@d**2/8+phi(At)-phi(t)
        v=np.log(pr@np.exp(Y)); assert v<=1e-13; worst[0]=max(worst[0],v/(t@t))
        # Theorem A
        tau=min(1,1/np.sqrt(sg*Rm)); t=th*tau*rng.choice([1,.3]); x0=l2*tau**2*Rm/4
        c=beta*(1-beta/2)
        def F(x):
            H=np.where(x<=x0,x/l2,tau**2*Rm/4*(1+np.log(np.maximum(x,1e-300)/x0)))
            return (x/8+2*sg*H)/c
        d=B@t; x=t@t; assert p@d**2>=max(l2*x,4*x*x/(abs(t).sum()**2*Rm))*(1-1e-9)
        At=t-beta/2*(X*d)@B; xx=(At**2).sum(1)
        v=np.log(pr@np.exp(sg*xx+X@d**2/8+F(xx)-F(np.array(x)))); assert v<=1e-13; worst[1]=max(worst[1],v/x)
    return kap,rs,Rm,worst

for name,g in dict(star8=star(8),spider6=spider(6),lolli44=lolli(4,4),path9=path(9)).items():
    for local in (0,1):
        q=marks(*g,local); assert q.max()<=15/64
        kap,rs,Rm,w=check(*g,law(g[1],q),True)
        print(f"{name:8s} local={local} kappa={kap:.3f} r*={rs:.1f} Rmax={Rm:.1f} worst log-mgf/|th|^2 {w[0]:.3g} {w[1]:.3g}")
# strongly correlated law: odd or even matching of a path, each with probability 1/2
n,E=path(10); k=len(E); lw={sum(1<<i for i in range(j,k,2)):.5 for j in (0,1)}
print("odd/even ",check(n,E,lw,False))

# Theorem D(i), exact: stationary covariance S = E A(S + sg(I-J/n))A for divisible load
def exact(n,E,lw,beta,sg):
    k=len(E); p=sum(pr*np.array([M>>i&1 for i in range(k)]) for M,pr in lw.items()); B,_,_,R=geom(n,E,p)
    N=np.eye(n)-1/n; K=np.zeros((n*n,n*n))
    for M,pr in lw.items():
        b=B[[i for i in range(k) if M>>i&1]]; A=np.eye(n)-beta/2*b.T@b; K+=pr*np.kron(A,A)
    K0=K@np.kron(N,N); S=np.linalg.solve(np.eye(n*n)-K0,sg*K0@N.ravel()).reshape(n,n)
    d=np.diag(S); V=d[:,None]+d[None]-2*S; off=~np.eye(n,dtype=bool)
    assert (V-sg*(R/beta-2))[off].min()>=-1e-9
    return V.max(),sg*(R.max()/beta-2)
for nm,g in dict(path12=path(12),spider5=spider(5),lolli44=lolli(4,4)).items():
    for beta in (.1,.5,1): print("exact var, lower bound",nm,beta,*np.round(exact(*g,law(g[1],marks(*g,1)),beta,1.),2))

def simulate(n,E,beta,m,T,seed,burn):
    r=np.random.default_rng(seed); E=np.array(E); q=marks(n,E,1); X=np.zeros(n); gaps=[]; pair=[]
    for t in range(T):
        X+=np.bincount(r.integers(n,size=m),minlength=n)
        e=E[r.random(len(E))<q]; c=np.bincount(e.ravel(),minlength=n)
        e=e[(c[e[:,0]]==1)&(c[e[:,1]]==1)]
        z=beta*(X[e[:,0]]-X[e[:,1]])/2; f=np.floor(z); z=f+(r.random(len(z))<z-f)
        X[e[:,0]]-=z; X[e[:,1]]+=z
        if t>=burn: gaps.append(X.max()-X.min()); pair.append((X[0]-X[-1])**2)
    assert X.sum()==T*m
    return np.mean(gaps),np.mean(pair)
for nm,(n,E),beta,m in [("spider10",spider(10),1,21),("lolli5+7",lolli(5,7),1,12),("path12",path(12),.5,12),("path12",path(12),1,120)]:
    q=marks(n,E,1); A=[set(e) for e in E]
    p=np.array([q[i]*np.prod([1-q[j] for j in range(len(E)) if j!=i and A[i]&A[j]]) for i in range(len(E))])
    _,_,_,R=geom(n,E,p); rs=max(R[u,v] for u,v in E); Rm=R.max(); sg=m/n; lg=np.log(n); s=7*sg*rs
    a=3*np.sqrt(sg*Rm*lg/beta)+5*np.sqrt((1+s)*lg/beta)+16*np.sqrt(1+s)*lg
    b=12*lg*np.sqrt(sg*Rm/beta)+4*lg+2*np.sqrt(lg/beta)
    g,v=simulate(n,E,beta,m,150000,3,20000); low=sg*(R[0,-1]/beta-2)
    print(f"{nm} beta={beta} m={m}: gap {g:.1f} <= B {a:.0f}, A {b:.0f}; var {v:.1f} >= {low:.1f}; sqrt(sg R/beta) {np.sqrt(sg*Rm/beta):.1f}")
    assert g<=min(a,b) and v>=.9*low   # sampling slack; the exact check is above
print("ok")
