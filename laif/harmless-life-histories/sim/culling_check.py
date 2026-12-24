"""Random webs: upper bound of Theorem 1, exact identity (2), converse of Theorem 2 with a two-year pulse."""
import numpy as np, itertools
from scipy.optimize import minimize
rng=np.random.default_rng(1)
sym=lambda M:(M+M.T)/2
mineig=lambda M:np.linalg.eigvalsh(sym(M))[0]
def web(n,scale=1.):
    """random web with interior stationary point: choose q,C,x,w; E,p,r follow"""
    while True:
        q=rng.uniform(.5,2,n); C=rng.normal(size=(n,n))*rng.uniform(.1,1.2); x=rng.uniform(.2,2,n)*scale
        w=rng.uniform(.2,2,n); M=np.diag(q)-C; z=(w*x)@M
        if (z>0.01).all():
            E=1/(1+z/w); return q,C,x,w,E,w/E,M@x-np.log(E)
def gain(q,C,x,w,E,p,r,b,lag):
    """b: (period,n); lag[i][j] integer. exact average yield minus Y*"""
    n=len(q); L=np.array([[sum(C[i,j]*b[(t-lag[i][j])%len(b),j] for j in range(n)) for i in range(n)] for t in range(len(b))])
    s=b*np.exp(q*b-L-r); return (p*(b-s)).sum(1).mean()-(p*x*(1-E)).sum()
# A upper bound, large amplitudes; identity
na=0; worst=-9
for _ in range(1500):
    n=rng.integers(1,4); W=web(n); q,C,x,w,E,p,r=W; H=np.diag(q)-abs(C)
    P=rng.integers(2,6); b=x*np.exp(rng.normal(size=(P,n))*rng.choice([.05,.4,1.5])); lag=rng.integers(1,6,(n,n))
    g=gain(*W,b,lag)
    L=np.array([[sum(C[i,j]*(b[(t-lag[i][j])%P,j]-x[j]) for j in range(n)) for i in range(n)] for t in range(P)])
    v=np.log(b/x); sg=v+q*(b-x)-L; ph=lambda y:np.exp(y)-1-y
    idn=(w*x*(ph(v)-ph(sg))).sum(1).mean(); assert abs(g-idn)<1e-8*(1+abs(ph(sg)).max()*10),(g,idn)
    if mineig(np.diag(w)@H)>=0: na+=1; worst=max(worst,g); assert g<=1e-9
print("A ok, webs inside condition",na,"largest gain",worst)
# B converse: two-year pulse, sign pattern through parity of lags
nb=0;ins=0
for _ in range(1500):
    n=rng.integers(1,4); W=web(n); q,C,x,w,E,p,r=W; H=np.diag(q)-abs(C)
    Q=np.diag(w)@H; Q=Q+Q.T+H.T@np.diag(w*x)@H; K=np.diag(1/x)+H
    e,V=np.linalg.eigh(Q)
    Mm=(np.linalg.eigvals(K).real>0).all()
    if Mm and e[0]>=0: assert (np.linalg.eigvals(H).real>-1e-9).all(); ins+=1   # harmless is necessary
    if Mm and e[0]<-1e-3:
        # nonneg vector: top singular vector of K^-1
        R=np.diag((w/x)**.5)@np.linalg.inv(K)@np.diag((w*x)**-.5)
        U,S,Vt=np.linalg.svd(R); assert S[0]>1
        u=abs(U[:,0])/(w/x)**.5; eps=1e-3*min(x/u.max()); lag=np.where(C>0,2,1)
        b=np.array([x+eps*u,x-eps*u]); g=gain(*W,b,lag)
        pred=-eps**2/2*(u@Q@u); assert g>0 and abs(g/pred-1)<.1,(g,pred); nb+=1
print("B ok, pulse wins in",nb,"inside necessary cond.",ins)
