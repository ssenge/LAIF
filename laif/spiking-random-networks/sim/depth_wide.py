"""Checks for proofs/DEPTH.md at large width. A layer enters the next one only through the Gram matrix of its 2T partial-sum vectors
(A_1..A_T, B_1-A_1..B_T-A_T), so each layer is sampled as iid 2T-dim Gaussians: exact in law for finite width."""
import numpy as np, time
from itertools import product
from scipy.stats import norm
rng=np.random.default_rng(20261226); t0=time.time()
def spikes(U,th):                      # U (...,T) cumulative drives, direct rule (*)
    N=np.zeros(U.shape[:-1]); S=np.empty(U.shape)
    for k in range(U.shape[-1]):
        f=U[...,k]>th*(1+N); S[...,k]=np.where(f,1.,-1.); N+=f
    return S
def root(G):                           # batch root of PSD Gram, scaled to keep small differences
    d=np.sqrt(np.maximum(np.einsum('...ii->...i',G),0)); s=np.where(d>0,d,1)
    v,Q=np.linalg.eigh(G/s[...,:,None]/s[...,None,:]); return d[...,:,None]*Q*np.sqrt(np.clip(v,0,None))[...,None,:]
def gram0(T,nu):
    j=np.arange(1,T+1); J=np.outer(j,j).astype(float); return np.block([[J,-2*nu*J],[-2*nu*J,4*nu*J]])
def run(T,th,nu,widths,R,M,nL=2):
    """R networks, M disjoint output groups each; returns classifier flip prob, se, neuron prob, unfrozen frac of layers"""
    G=np.broadcast_to(gram0(T,nu),(R,2*T,2*T)); q=[]
    def layer(G,m):
        Z=rng.standard_normal((R,m,2*T))@np.swapaxes(root(G),-1,-2)
        return spikes(Z[...,:T],th),spikes(Z[...,:T]+Z[...,T:],th)
    for m in widths:
        a,b=layer(G,m); q.append((a!=a[...,:1]).any(-1).mean())
        V=np.concatenate([a.cumsum(-1),(b-a).cumsum(-1)],-1); G=np.swapaxes(V,1,2)@V/m
    a,b=layer(G,M*nL); d=(a!=b).any(-1).mean()
    f=[s.sum(-1).reshape(R,M,nL).argmax(-1) for s in (a,b)]; c=(f[0]!=f[1]).mean(1)
    return c.mean(),c.std()/R**.5,d,q
print("1. Theorem 4: classifier, nu=1/n, P/nu^(2^-L)")
for T,th in ((2,.5),(3,.5),(3,2.),(5,1.)):
    for L in (1,2,3):
        o=[]
        for n,R,M in ((100,1500,40),(1600,200,300),(25600,20,2000)):
            c,s,d,_=run(T,th,1/n,[n]*(L-1),R,M); o.append((c,s))
        c=np.array(o); r=c[:,0]*np.array([100,1600,25600.])**.5**L
        print(f"  T={T} th={th} L={L} ratios {r.round(3)} relse {(c[:,1]/c[:,0]).round(3)} slopes {(-np.diff(np.log(c[:,0]))/np.log(16)).round(3)} target {.5**L}")
        assert abs(np.log(c[1,0]/c[2,0])/np.log(16)-.5**L)<.05
print("2. Theorem 2: static, small theta, all widths; neuron prob / nu^(2^-L)")
w=0
for T in (2,4):
    for th in (1e-8,1e-4,1e-2,.1,.5):
        for nu in (1e-2,1e-4,1e-6):
            for W in ([1],[3],[int(nu**-.25)],[300],[1,1],[2,50],[50,2],[int(nu**-.375),int(nu**-.125)+1]):
                c,s,d,q=run(T,th,nu,W,300 if max(W)>60 else 3000,40); w=max(w,d/nu**.5**(len(W)+1)); 
                assert d<=T*(T+1)/2*W[0]*nu**.5+.02
print(f"  max ratio {w:.3f}")
for T in (2,4):
    for th in (1e-3,1e-2,.03):
        for q0 in (0,): 
            q=run(T,th,1e-4,[4000,4000,4000],40,10)[3]; b=[.4*th]+[T*(T+1)*x**.5+.4*th for x in q[:-1]]
            print(f"  freezing T={T} th={th}: q={np.round(q,5)} Step-1 bounds {np.round(b,4)}"); assert all(x<=y*1.1+1e-4 for x,y in zip(q,b))
print("3. Lemma 3, set inclusion on random weighted configurations")
cnt=0; minr=9
for T in (2,3,4):
    pats=np.array(list(product((-1.,1.),repeat=T))); m0=len(pats)
    for _ in range(400):
        th=10**rng.uniform(-2,1); wt=rng.dirichlet(np.full(m0,.4)); wt=.95*wt; wt[-1]+=.05
        k=T; A=pats.cumsum(1); s2=(wt[:,None]*A**2).sum(0); J=int(np.argmax(s2.round(12))); C=(wt[:,None]*A).T@A
        mar=min([1.]+[s2[J]-C[j,J] for j in range(T) if j!=J]); dl=(mar/(48*T**4))**2*rng.uniform(.2,1)
        ex=rng.integers(m0,size=4),rng.integers(m0,size=4); sh=rng.dirichlet(np.ones(4))*dl
        sh=np.minimum(sh,wt[ex[0]]/4); keep=wt.copy(); np.subtract.at(keep,ex[0],sh)
        a=np.vstack([A*np.sqrt(keep)[:,None],A[ex[0]]*np.sqrt(sh)[:,None]]); b=np.vstack([A*np.sqrt(keep)[:,None],A[ex[1]]*np.sqrt(sh)[:,None]])
        dJ=sh[A[ex[0],J]!=A[ex[1],J]].sum()
        if dJ<1e-14: continue
        sg=np.sqrt(a[:,J]@a[:,J]); u=a[:,J]/sg; D=b[:,J]-a[:,J]; z1=D@u; e=D-z1*u; tp=np.linalg.norm(e); e=e/tp if tp>1e-13 else None
        if e is None: continue
        eta=th*mar/(4*T*T); lo,hi=0,0
        for _ in range(20):
            xi=rng.uniform(eta/4/T,eta/2/T)*(1 if z1>=0 else -1)
            g2=rng.normal(size=len(u)); 
            for _ in range(2): g2-=g2@u*u; g2-=g2@e*e
            g2*=eta/2/max(np.abs(g2@a).max(),np.abs(g2@b).max())
            I=sorted((th/sg,(th-tp*xi)/(sg+z1))); ln=I[1]-I[0]
            assert ln>=eta*np.hypot(z1,tp)/(4*T**3)*(1-1e-6) and np.hypot(z1,tp)>=2*np.sqrt(dJ)*(1-1e-6) and ln<=th*mar/(6*T**3)*(1+1e-6)
            G=I[0]+ln*rng.uniform(.05,.95); X=(G*u+xi*e+g2)@a; Y=(G*u+xi*e+g2)@b
            assert (X>th).any()!=(Y>th).any() and G<=2*th; cnt+=1
print(f"  {cnt} draws, inclusion and both length bounds hold; time {time.time()-t0:.0f}s")
