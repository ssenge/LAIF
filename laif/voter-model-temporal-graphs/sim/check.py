"""Checks for proofs/PROOFS.md. (a) exact one-window drop of g, (b) exact consensus times, (c) adaptive lower-bound graphs,
(d) scaling of the adaptive chain, (e) oblivious matching example."""
import numpy as np, itertools, math
rng=np.random.default_rng(7)

# ---------- upper bound: exact on all 2^n states ----------
def kernel(A,d):
    n=len(d); N=1<<n; X=(np.arange(N)[:,None]>>np.arange(n))&1
    p=.5*X+.5*(X@(A/d[:,None]).T)                 # P(v has opinion 1 next)
    Q=np.ones((N,1))
    for v in range(n-1,-1,-1): Q=np.concatenate([Q[...,None]*(1-p[:,v])[:,None,None],Q[...,None]*p[:,v][:,None,None]],2).reshape(N,-1)
    return Q,X                                     # first factor = highest bit, so column index = state
def phi_window(As,d):
    n=len(d); m2=d.sum(); best=9
    for s in range(1,2**n-1):
        x=np.array([(s>>i)&1 for i in range(n)]); v=x@d
        if 2*v<=m2: best=min(best,max(x@A@(1-x) for A in As)/v)
    return best
def potential(pi,phi,grid=40000):
    p=np.sort(pi); cum=np.cumsum(p); pm=p[0]
    def J(u,x):                                    # integral_0^u min(pi*(s),x) ds
        lo=cum-p; return (np.minimum(p,x)*np.clip(u-lo,0,p)).sum()
    ys=(np.arange(grid)+.5)/(2*grid); k=np.array([1/J(phi*y/12,y/2) for y in np.maximum(ys,2*pm)])
    w=k/(2*grid); tail=np.concatenate([np.cumsum(w[::-1])[::-1],[0]]); low=np.concatenate([[0],np.cumsum(ys*w)])
    def g(x):
        x=min(x,1-x); i=int(round(x*2*grid)); return low[i]+x*tail[i]
    N=(np.clip(phi/48-(cum-p),0,p)/p).sum(); bound=576*N/phi**2+48/phi*(1+max(0,math.log(1/(4*pm))))
    assert g(.5)<=bound*1.001,(g(.5),bound)
    return g
def switch(A,k):                                   # random degree-preserving double edge swaps
    A=A.copy()
    for _ in range(k):
        E=np.argwhere(np.triu(A)); (a,b),(c,e)=E[rng.integers(len(E))],E[rng.integers(len(E))]
        if rng.random()<.5: c,e=e,c
        if len({a,b,c,e})==4 and not A[a,c] and not A[b,e]:
            A[a,b]=A[b,a]=A[c,e]=A[e,c]=0; A[a,c]=A[c,a]=A[b,e]=A[e,b]=1
    return A
worst=9; worstT=0; tested=0; irr=0
for trial in range(400):
    n=int(rng.integers(4,8)); A=np.triu(rng.random((n,n))<rng.choice([.3,.5,.7]),1).astype(int); A=A+A.T
    d=A.sum(1)
    if d.min()==0: continue
    L=int(rng.integers(1,6)); As=[switch(A,6) for _ in range(L)]; phi=phi_window(As,d)
    if phi<=0: continue
    pi=d/d.sum(); g=potential(pi,phi,4000); R=np.eye(2**n)
    for B in As: assert (B.sum(1)==d).all(); Q,X=kernel(B,d); R=R@Q
    assert abs(R.sum(1)-1).max()<1e-9
    M=X@pi; assert abs(R@M-M).max()<1e-9           # volume martingale
    G=np.array([g(x) for x in M]); drop=(G-R@G)[1:-1]; worst=min(worst,drop.min()); tested+=1; irr+=d.min()<d.max()
    I=np.arange(1,2**n-1); T=np.linalg.solve(np.eye(len(I))-R[np.ix_(I,I)],np.ones(len(I)))  # expected windows
    assert (T<=8*G[1:-1]+1e-6).all(); m=d.sum()/2
    assert T.max()<=5000*n/phi**2 and T.max()<=576*m/(d.min()*phi)
    worstT=max(worstT,T.max()*phi**2/n)
print(f"(a,b) windows {tested}, irregular {irr}; min drop {worst:.2f} (theorem 0.125); max windows*phi^2/n {worstT:.2f} (theorem 5000)")
assert tested>100 and worst>=.125

# ---------- adaptive lower bound graphs ----------
def build(H,d,H0,L0,mode):
    """heavies 0..H-1, lights H..2H-1; first H0 heavies and first L0 lights have opinion 0"""
    D=2*(H//5); A=np.zeros((2*H,2*H),int); hv=[np.arange(H0),np.arange(H0,H)]; lt=[H+np.arange(L0),H+np.arange(L0,H)]; ptr=[0,0]
    def attach(v,i,c):
        for _ in range(c): w=hv[i][ptr[i]%len(hv[i])]; ptr[i]+=1; assert A[v,w]==0; A[v,w]=A[w,v]=1
    if mode=="normal":
        e=d*H//16; a=b=0; q=[e//L0+(i<e%L0) for i in range(L0)]
        for v,c in zip(lt[0],q):
            for _ in range(c): w=lt[1][b%len(lt[1])]; b+=1; assert A[v,w]==0; A[v,w]=A[w,v]=1
        assert A[H:].sum(1).max()<=d//2
        for i in (0,1):
            for v in lt[i]: attach(v,i,d-A[v,H:].sum())
    elif mode=="idle":
        for i in (0,1):
            for v in lt[i]: attach(v,i,d)
    else:                                          # reset, lights of opinion 0 are few
        for v in lt[0]: attach(v,0,d)
        for v in lt[1]: attach(v,0,d//2)
        for v in lt[1]: attach(v,1,d//2)
    for i in (0,1):                                # Havel-Hakimi on the heavies of each opinion
        r={v:D-A[v].sum() for v in hv[i]}; assert sum(r.values())%2==0 and max(r.values())-min(r.values())<=1
        while r:
            v=max(r,key=r.get); c=r.pop(v)
            for w in sorted(r,key=r.get,reverse=True)[:c]: r[w]-=1; assert r[w]>=0 and A[v,w]==0; A[v,w]=A[w,v]=1
    deg=A.sum(1); assert (deg[:H]==D).all() and (deg[H:]==d).all(); return A,D
H,d=400,4
for mode,cases in {"normal":[(200,200),(182,102),(218,298)],"reset":[(200,0),(181,60),(219,99)],"idle":[(200,200),(181,50)]}.items():
    for H0,L0 in cases:
        A,D=build(H,d,H0,L0,mode); deg=A.sum(1); op=np.r_[np.arange(H)>=H0,np.arange(H)>=L0].astype(int)
        exposed=(A*(op[:,None]!=op[None])).sum(1)
        if mode!="reset": assert exposed[:H].max()==0
        if mode=="idle": assert exposed.max()==0; continue
        lo=9
        # second eigenvector sweep, the opinion cut with perturbations, random sets
        W=A/np.sqrt(np.outer(deg,deg)); w,U=np.linalg.eigh(W); f=U[:,-2]/np.sqrt(deg); S=[f>=t for t in f]
        S+=[((op==0)^(rng.random(2*H)<q)) for q in (0,.01,.1,.3) for _ in range(50)]+[rng.random(2*H)<q for q in (.01,.1,.5) for _ in range(50)]
        for s in S:
            s=s.astype(int)
            if s@deg>deg.sum()/2: s=1-s
            if s.any(): lo=min(lo,(s@A@(1-s))/(s@deg))
        assert lo>=d/(40*H); print("(c)",mode,H0,L0,f"smallest conductance met {lo:.4f}, d/(40H) = {d/(40*H):.4f}, gap {1-w[-2]:.4f}")

# ---------- scaling of the adaptive chain in the counts (heavies of opinion 0, lights of opinion 0) ----------
def adaptive(H,d,runs):
    D=2*(H//5); h=np.full(runs,H//2); l=np.full(runs,H//2); T=np.zeros(runs); res=np.zeros(runs); on=np.ones(runs,bool); t=0
    while on.any():
        lowL=4*l<H; highL=4*l>3*H; nor=~(lowL|highL)
        # light flips: exposure e edges spread evenly (rounded degrees replaced by the average)
        q=d*H/16/2/d; a=rng.binomial(l,np.where(nor,np.minimum(q/np.maximum(l,1),.5),0)); b=rng.binomial(H-l,np.where(nor,np.minimum(q/np.maximum(H-l,1),.5),0))
        up=rng.binomial(H-l,np.where(lowL,.25,0)); dn=rng.binomial(l,np.where(highL,.25,0))
        h0=rng.binomial(h,np.where(lowL,(H-l)*d/4/(D*h),0)); h1=rng.binomial(H-h,np.where(highL,l*d/4/(D*(H-h)),0))
        t+=1; res+=on&~nor; l=np.where(on,l-a+b+up-dn,l); h=np.where(on,h-h0+h1,h); on&=(20*h>=9*H)&(20*h<=11*H); T[~on&(T==0)]=t
    return T.mean(),(res/T).mean()
for H,d in ((400,4),(400,8),(800,8),(800,4)):
    T,r=adaptive(H,d,40); D=2*(H//5); print("(d)",H,d,f"exit time {T:.0f}, T*(d/D)^2/H = {T*(d/D)**2/H:.4f}, resets per step*H = {r*H:.2f}"); assert T*(d/D)**2/H>1e-4

# ---------- oblivious example: matchings of a cubic bipartite graph, long phases ----------
n=32; k=n//2; best=None
for _ in range(200):                               # circulant-type matchings i -> i+s on Z_k, pick a large gap
    ms=[rng.permutation(k) for _ in range(3)]; A=np.zeros((n,n),int)
    for p in ms: A[np.arange(k),k+p]+=1; A[k+p,np.arange(k)]+=1
    if A.max()==1:
        gap=3-np.sort(np.linalg.eigvalsh(A))[-2]
        if best is None or gap>best[0]: best=(gap,ms)
Ps=[]
for p in best[1]:
    B=np.zeros((n,n)); B[np.arange(k),k+p]=1; B[k+p,np.arange(k)]=1; Ps.append((np.eye(n)+B)/2)
for ell in (1,2,5,20):
    F=np.full((n,n),1/n**2); np.fill_diagonal(F,0)  # not yet met
    for j in range(1,n//4+1):
        for _ in range(ell): F=Ps[j%3].T@F@Ps[j%3]; np.fill_diagonal(F,0)
        assert 1-F.sum()<=2*j/n+1e-12
    print("(e) phase length",ell,f"P(met after n/4 phases) = {1-F.sum():.3f} <= 1/2")
print("all checks passed")
