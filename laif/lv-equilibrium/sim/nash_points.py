"""Nash points of M = KG-I (explosion.md): share of matrices without a Nash point of value <= 0, by enumeration for small S and
one Nash point per matrix by a complementary path for larger S; explosion times on the face of a Nash point of the transpose."""
import numpy as np, itertools
rng=np.random.default_rng(1)
def ell(S,g):
    a=rng.standard_normal((S,S)); U=np.triu(a,1); V=np.triu(rng.standard_normal((S,S)),1)
    G=U+(g*U+np.sqrt(1-g*g)*V).T+np.diag(np.sqrt(1+g)*rng.standard_normal(S)); return G/np.sqrt(S)
def allnash(M):
    S=len(M); out=[]
    for k in range(1,S+1):
        J=np.array(list(itertools.combinations(range(S),k)))
        B=M[J[:,:,None],J[:,None,:]]; u=np.linalg.solve(B,np.ones((len(J),k,1)))[...,0]
        ok=(u>0).all(1)|(u<0).all(1)
        for j,w in zip(J[ok],u[ok]):
            v=np.zeros(S); v[j]=w/w.sum(); lam=1/w.sum()
            z=M@v-lam; z[j]=0
            if (z<=0).all(): out.append((lam,k))
    return out
def lemke(M,maxit=20000):
    """symmetric NE of M: LCP w = q0+ (c-M) z with c-M>0, q0=-1 ; returns y"""
    S=len(M); A=(M.max()+1)-M; T=np.hstack([np.eye(S),-A,-np.ones((S,1)),-np.ones((S,1))]) # w - A z - z0 = -1
    # perturb covering vector for generic paths
    d=rng.uniform(.5,1.5,S); T[:,2*S]=-d; bas=list(range(S)); r=(-T[:,-1]/d).argmin() if 0 else (1/d).argmax()
    def piv(r,c):
        T[r]/=T[r,c]; m=np.arange(S)!=r; T[m]-=np.outer(T[m,c],T[r])
    piv(r,2*S); lv=bas[r]; bas[r]=2*S
    for _ in range(maxit):
        c=(lv+S)%(2*S); col=T[:,c]; p=col>1e-11
        if not p.any(): return None
        rat=np.where(p,T[:,-1]/np.where(p,col,1),np.inf); r=rat.argmin(); 
        z0=[i for i in range(S) if bas[i]==2*S][0]
        if rat[z0]<=rat[r]+1e-13: r=z0
        lv=bas[r]; piv(r,c); bas[r]=c
        if lv==2*S:
            z=np.zeros(2*S); 
            for i,b in enumerate(bas): z[b]=T[i,-1]
            return z[S:]/z[S:].sum()
    return None
for g in (0,-.5,.5):
    for f in (.7,1.5,2.5):
        K=f*2**.5/(1+g); out=[]
        for S in (5,9,12):
            n=200 if S<12 else 40
            out.append(round(np.mean([min(l for l,_ in allnash(K*ell(S,g)-np.eye(S)))>0 for _ in range(n)]),2))
        print('gamma',g,'K/limit',f,'share without Nash value <= 0, S=5,9,12:',*out,flush=True)
for g in (0,-.5,.5):
    for f in (.8,1.27):
        K=f*2**.5/(1+g); r=[]
        for _ in range(20):
            M=K*ell(200,g)-np.eye(200); y=lemke(M)
            if y is not None: l=(M@y).max(); assert abs(y@M@y-l)<1e-6; r.append(l>0)
        print('gamma',g,'K/limit',f,'S=200: value > 0 in',sum(r),'of',len(r),flush=True)
worst=0; runs=0                                  # explosion within the time bound of Theorem 3, rates 0, starts uniform in [.5,1.5]
for _ in range(20):
    S=30; M=1.8*ell(S,0)-np.eye(S); w=lemke(M.T)
    if w is None or (M.T@w).max()<=0: continue
    J=w>1e-12; l=(M.T@w).max(); x=rng.uniform(.5,1.5,J.sum()); B=M[np.ix_(J,J)]; bound=np.exp(-(w[J]*np.log(x)).sum())/l
    L=np.log(x); t=0
    while L.max()<np.log(1e9):
        k=B@np.exp(L); h=.02/np.abs(k).max(); L=L+h*(B@np.exp(L+h/2*k)); t+=h; assert t<=bound
    worst=max(worst,t/bound); runs+=1
print('face of the transpose, S=30: runs',runs,'all exceed 1e9 within the bound, largest time/bound',round(worst,3)); assert runs>5
