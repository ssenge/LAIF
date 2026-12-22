"""Two-sided bounds on the loss barrier of two-layer ReLU networks after permutation."""
import numpy as np
from scipy.optimize import linear_sum_assignment as lsa
rng=np.random.default_rng(0)
def K(U,V,d):   # E relu(u.x) relu(v.x), x uniform on the unit sphere of R^d
    nu=np.linalg.norm(U,axis=1);nv=np.linalg.norm(V,axis=1); P=np.outer(nu,nv)
    c=np.clip(np.divide(U@V.T,P,out=np.ones_like(P),where=P>0),-1,1); f=np.arccos(c)
    return P*(np.sin(f)+(np.pi-f)*c)/(2*np.pi*d)
def loss(W,M,d):
    T=np.eye(M,d); return .5*(K(W,W,d).sum()-2*K(W,T,d).sum()+K(T,T,d).sum())
def rand(m,M):
    k=1+rng.multinomial(m-M,np.ones(M)/M); t=np.repeat(np.arange(M),k)
    return t,np.concatenate([rng.dirichlet(np.ones(a)) for a in k])
def cost(a,b): (t,r),(u,s)=a,b; return np.where(t[:,None]==u[None],0,np.minimum(r[:,None],s[None]))
def bar(a,b,p,M,d):
    m=len(a[0]); A=np.zeros((m,d));A[np.arange(m),a[0]]=a[1];B=np.zeros((m,d));B[np.arange(m),b[0][p]]=b[1][p]
    return max(loss((1-l)*A+l*B,M,d) for l in np.linspace(0,1,11))
lo,hi=9,0
def W(a,b,M,d,rnd=False):
    global lo,hi
    C=cost(a,b); p=lsa(C)[1] if not rnd else rng.permutation(len(a[0])); w=C[np.arange(len(p)),p].sum(); be=bar(a,b,p,M,d)
    if w>1e-9: q=be*d/w**2; lo=min(lo,q);hi=max(hi,q); assert .0043<=q<=.41,(q,)
    else: assert be<1e-9
    return w,be
for M in (4,8,16):
    d=M; L0=.5*K(np.eye(M),np.eye(M),d).sum()
    for q in (2,4,8,16,32):
        m=M*q; R=[]
        for _ in range(30):
            a,b=rand(m,M),rand(m,M); w,be=W(a,b,M,d); W(a,b,M,d,True)
            n=np.abs(np.bincount(a[0],minlength=M)-np.bincount(b[0],minlength=M)).sum()//2
            al=np.sort(np.r_[a[1],b[1]]); assert w>=al[:n].sum()-1e-9
            up=0
            for j in range(M):
                x,y=np.sort(a[1][a[0]==j]),np.sort(b[1][b[0]==j]); up+=x[:max(0,len(x)-len(y))].sum()
            assert w<=up+1e-9; R.append((w,be))
        R=np.array(R); print(f'M={M} m/M={q}: E W*m/M^2={R[:,0].mean()*q/M:.3f}  rel barrier*(m/M)^2={R[:,1].mean()/L0*q*q:.3f}')
    # worst case: extra neurons of one net on the first half of the types, of the other on the second half
    for q in (2,8,32):
        e=(q-1)*M//(M//2)
        def wc(h): 
            k=np.ones(M,int); k[h]+=e; return np.repeat(np.arange(M),k),np.concatenate([np.ones(x)/x for x in k])
        w,be=W(wc(slice(0,M//2)),wc(slice(M//2,M)),M,d); assert w>=(M//2)*(e-1)/(e+1); print(f'   worst-case family m/M={q}: W/M={w/M:.3f} rel barrier={be/L0:.4f}')
print('beta*d/W^2 range',lo,hi)
