"""One symmetric Nash point y of M = KG-I per matrix (complementary pivoting); share of matrices with value y.My > 0.
Usage: nash_threshold.py out.csv ; S = 50, 200, 100 matrices per point, K = f*sqrt(2)/(1+gamma)."""
import numpy as np, sys
rng=np.random.default_rng(7)
def ell(S,g):
    a=rng.standard_normal((S,S)); U=np.triu(a,1); V=np.triu(rng.standard_normal((S,S)),1)
    G=U+(g*U+np.sqrt(1-g*g)*V).T+np.diag(np.sqrt(1+g)*rng.standard_normal(S)); return G/np.sqrt(S)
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

with open(sys.argv[1],'w') as o:
    print('gamma,S,f,share,found',file=o)
    for g in (-.5,0,.5):
        for S in (50,200):
            for f in (.6,.7,.8,.9,1.,1.1,1.2,1.3,1.4):
                r=[]
                for _ in range(100):
                    M=f*2**.5/(1+g)*ell(S,g)-np.eye(S); y=lemke(M)
                    if y is None: continue
                    v=M@y; l=v.max(); assert y.min()>-1e-9 and abs(y@v-l)<1e-6; r.append(l>0)
                print(g,S,f,round(np.mean(r),3),len(r),sep=',',file=o,flush=True)
