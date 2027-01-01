"""Checks for proofs/PROOFS.md. Weighted graphs stand for graphs with equal-size layers (equitable quotients)."""
import numpy as np, time
from scipy.sparse import csc_matrix, identity
from scipy.sparse.linalg import spsolve
def phi(d,p): return np.sign(d)*np.abs(d)**(p-1)
class Net:
    """i,j,c: directed edges i->j with weight c (number of neighbours of i in class j); A = boundary classes"""
    def __init__(s,N,und,A):
        a=np.array(und,float); s.N=N
        s.i=np.r_[a[:,0],a[:,1]].astype(int); s.j=np.r_[a[:,1],a[:,0]].astype(int); s.c=np.r_[a[:,2],a[:,2]]
        s.I=np.setdiff1d(np.arange(N),A)
    def mean(s,w,p):
        lo=np.full(s.N,np.inf); hi=-lo
        np.minimum.at(lo,s.i,w[s.j]); np.maximum.at(hi,s.i,w[s.j])
        for _ in range(75):
            x=(lo+hi)/2; up=np.bincount(s.i,s.c*phi(w[s.j]-x[s.i],p),s.N)>0
            lo=np.where(up,x,lo); hi=np.where(up,hi,x)
        return (lo+hi)/2
    def solve(s,p,tol=1e-8):
        w=np.zeros(s.N); I=s.I; r0=1.
        for r in np.exp(np.linspace(0,np.log(p-1),int(abs(np.log(p-1))/.2)+2))+1:
            for _ in range(300):
                x=s.mean(w,r); res=(1+x-w)[I]; m=abs(res).max()
                if m<tol*max(1,w.max()): break
                d=np.abs(w[s.j]-x[s.i]); top=np.zeros(s.N); np.maximum.at(top,s.i,d)
                k=s.c*np.maximum(d,1e-9*(1+top[s.i]))**(r-2); k/=np.bincount(s.i,k,s.N)[s.i]
                M=identity(s.N,format='csc')-csc_matrix((k,(s.i,s.j)),(s.N,s.N)); st=spsolve(M[I][:,I].tocsc(),res); t=1.
                while t>1e-7:
                    v=w.copy(); v[I]+=t*st
                    if abs((1+s.mean(v,r)-v)[I]).max()<(1-t/4)*m: break
                    t/=2
                w=v
        assert m<1e-6*max(1,w.max()),('solver',p,m)
        return w
def fam(l,m):
    """layers 0..2l, consecutive ones with m neighbours each way, far vertices with one edge to their copy in layer l"""
    return [(i,i+1,m) for i in range(2*l)]+[(l,l+j,1) for j in range(2,l+1)]
def sup(l,p):
    """supersolution of Theorem 1(a)"""
    x=np.zeros(2*l+1); s=np.ceil(3*2**(1/(p-1))*l+1)
    for i in range(1,l+1): x[i]=x[i-1]+s+2*(l-i)
    for j in range(1,l+1): x[l+j]=x[l]+j*(2*l+1-j)
    return x
def sub(l,m,p,q):
    """subsolution of Theorem 1(b)"""
    g=int((q-1)*l**(1-q+p)); assert 1<=g<=l/4
    y=np.cumsum([min(g,l-j) for j in range(1,l+1)]); G=1+((l/4)*(g*l/2)**(q-1)/m)**(1/(q-1))
    return np.r_[G*np.arange(l+1),G*l+y]
# Theorem 4, steps (1) and (3): energy drop of one update, and the drift of a centre with many leaves
def theorem4():
    rng = np.random.default_rng(5)
    def centre(y, c, p):                                   # l^p mean of values y with multiplicities c
        lo, hi = y.min(), y.max()
        for _ in range(80):
            x = (lo+hi)/2; d = y-x
            if (c*np.sign(d)*np.abs(d)**(p-1)).sum() > 0: lo = x
            else: hi = x
        return (lo+hi)/2
    for _ in range(1000):
        p = rng.uniform(1.1, 1.9); y = rng.random(8); c = rng.integers(1, 50, 8).astype(float); R = np.ptp(y); x = centre(y, c, p)
        t = rng.uniform(y.min(), y.max()); E = lambda z: (c*np.abs(z-y)**p).sum()
        assert E(t)-E(x) >= p*(p-1)/2*c.sum()*(t-x)**2*R**(p-2)-1e-9
        k, M = rng.integers(1, 50), rng.integers(100, 10**5); yy = np.r_[.5, rng.random(5)]; cc = np.r_[float(M), np.full(5, k/5)]
        assert abs(centre(yy, cc, p)-.5) <= (k/M)**(1/(p-1))+1e-9
    print('Theorem 4, steps (1) and (3): ok')

if __name__=="__main__":
    theorem4()
    t0=time.time()
    print("Theorem 1, exact w:")
    for p,q in [(1.2,1.5),(1.1,1.4),(1.5,1.75),(1.5,2),(2,3)]:
        L=(16,64,256,1024)[:4 if p<1.3 else 3]; R=[]
        for l in L:
            m=int(np.ceil(l**p)); n=Net(2*l+1,fam(l,m),[0]); a=n.solve(p); b=n.solve(q)
            assert (a<=sup(l,p)*(1+1e-6)).all(); R.append((a.max()/l**2,b.max()/l**2))
        R=np.array(R); ga=max(0,(q-p)*(2-q)/(q-1))
        print(p,q,'gamma %.3f'%ga,'W_p/l^2',R[:,0].round(2),'W_q/l^2',R[:,1].round(2),'slopes',(np.diff(np.log2(R[:,1]))/np.diff(np.log2(L))).round(3),'%.0fs'%(time.time()-t0),flush=True)
    for p,q in [(1.2,1.5),(1.1,1.4),(1.5,1.75),(1.1,1.9),(1.8,1.9)]:       # the two comparison functions, large l
        for l in (1000,10000,100000):
            m=int(np.ceil(l**p)); n=Net(2*l+1,fam(l,m),[0])
            x=sup(l,p); assert x.max()<=(3*2**(1/(p-1))+5)*l*l
            E=lambda x,r:np.bincount(n.i,n.c*phi(x[n.i]-1-x[n.j],r),n.N)[1:]/m       # sign test, no rounding of the mean
            assert E(x,p).min()>=-1e-9*np.abs(x).max()**(p-1)
            if 1<=int((q-1)*l**(1-q+p))<=l/4:
                v=sub(l,m,p,q); assert E(v,q).max()<=1e-9*np.abs(v).max()**(q-1),(p,q,l,E(v,q).max())
    print("comparison functions ok %.0fs"%(time.time()-t0),flush=True)
    for p,q in [(1.2,1.5),(1.1,1.4),(1.8,1.9)]:                                  # Theorem 3: layer 0 split into B (half) and the rest
        for l in (64,1000):
            m=2*int(np.ceil(l**p)/2+1); x=sup(l,p); s2=x[2]-x[1]; x1=2+3**(1/(p-1))*(s2+1); x[1:]+=x1-x[1]
            N=Net(2*l+2,[e for e in fam(l,m) if e[0]>0],[0]); i,j,c=(np.r_[a,b] for a,b in ((N.i,[1,1,2*l+1]),(N.j,[0,2*l+1,1]),(N.c,[m/2,m/2,2*m])))
            v=np.r_[x,x[1]+1]; r=np.bincount(i,c*phi(v[i]-1-v[j],p),2*l+2)[1:]; assert r.min()>=-1e-9*m*v.max()**(p-1),(p,l,r.min())
    rng=np.random.default_rng(1)                                                # Theorem 2, sanity on random graphs
    worst={}
    for _ in range(25):
        N=int(rng.integers(5,16)); und=[(i,int(rng.integers(0,i)),1) for i in range(1,N)]
        have={(a,b) for a,b,_ in und}; und+=[(a,b,1) for a in range(N) for b in range(a) if (a,b) not in have and rng.random()<.15]
        net=Net(N,und,[0]); W={p:net.solve(p).max() for p in (1.3,1.6,2,3,5)}
        for p in W:
            for q in W:
                if p<q:
                    a=1 if p<=2<=q else (q/(q-1)/2 if q<2 else 2*(p-1)/p)
                    r=W[q]/W[p]**a; worst[p,q]=max(worst.get((p,q),0),r); assert r<=3*(1+np.log(N))
    print("random graphs, max W_q/W_p^a:",{k:round(v,2) for k,v in worst.items()})
    print("all asserts passed, %.0fs"%(time.time()-t0))
