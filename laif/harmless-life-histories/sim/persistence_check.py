import numpy as np, sys, time
from persistence_sim import run
rng=np.random.default_rng(1); t0=time.time()
def kern(C,N,W,mask=None):   # each total at one random lag per web
    n=C.shape[1]; K=np.zeros((W,n,n,N)); s=rng.integers(0,N,(W,n,n))
    np.put_along_axis(K,s[...,None],C[...,None],3); return K
def chain(W,n):
    q=rng.uniform(.5,1.5,(W,n)); C=np.zeros((W,n,n)); r=np.empty((W,n))
    for k in range(n-1): C[:,k,k+1]=-rng.uniform(.5,5,W); C[:,k+1,k]=rng.uniform(.5,2.5,W)
    r[:,0]=rng.uniform(1.5,4,W); r[:,1:]=-rng.uniform(.05,.6,(W,n-1)); return r,q,C
D=lambda q:np.stack([np.diag(x) for x in q])
# 1. chains, n=3, four types of schedule: J>=0, top average >= equilibrium; full permanence if gcd=1
W,N,n=400,6,3; r,q,C=chain(W,n); M=D(q)-C; eq=np.linalg.solve(M,r[...,None])[...,0]
kind=np.arange(W)%3; phi=np.zeros((W,n,N))
for w in range(W):
    for i in range(n):
        if kind[w]==0: phi[w,i,rng.integers(0,N)]=1            # once, any age
        elif kind[w]==1: a=rng.integers(0,N-1); phi[w,i,a]=.9; phi[w,i,a+1]=.1   # gcd 1
        else: phi[w,i,:]=rng.dirichlet(np.ones(N))
x,lo,hi,lb=run(r,q,phi,kern(C,N,W),14000,4000,rng)
J=np.einsum('wij,wj->wi',M,x)-r
ok=eq[:,2]>.02; fl=(hi.max(1)>1.05*x.max(1))
print('1 chains: feasible',ok.sum(),'fluctuating',(ok&fl).sum(),'min J',J.min(),'min top avg/eq',(x[ok,2]/eq[ok,2]).min(),
 'max',(x[ok,2]/eq[ok,2]).max(),'min window b gcd1',lo[ok&(kind>0)].min())
assert J.min()>-.02 and (x[ok,2]-eq[ok,2]).min()>-.02 and lo[ok&(kind>0)].min()>0
resc=(eq[:,2]<-.02)&(x[:,2]>.02); print('  top species present though equilibrium says no:',resc.sum(),'of',(eq[:,2]<-.02).sum())
# 2. all breed at age 1, arbitrary lags: averages = equilibrium if all persist
W=300; r,q,C=chain(W,n); M=D(q)-C; eq=np.linalg.solve(M,r[...,None])[...,0]
phi=np.zeros((W,n,N)); phi[:,:,0]=1
x,lo,hi,lb=run(r,q,phi,kern(C,N,W),14000,4000,rng); ok=eq[:,2]>.05; fl=hi.max(1)>1.05*x.max(1)
dl=run.dlog; bal=np.abs(r-np.einsum('wij,wj->wi',M,x)-dl).max(); print('2 balance identity error',bal); assert bal<.02
err=np.abs(x-eq).max(1); print('  share with error<.05',(err[ok]<.05).mean(),'worst mean log change',np.abs(dl[ok]).max(),'max err where log change<.002',err[ok&(np.abs(dl).max(1)<.002)].max()); print('2 annual: feasible',ok.sum(),'fluct',(ok&fl).sum(),'max err',err[ok].max(),'max top avg if eq<-.02',x[eq[:,2]<-.02,2].max())
# 3. pairs, all sign patterns, gcd 1, small starts: persistence iff mutual invasibility
W=600; q=rng.uniform(.8,1.5,(W,2)); C=np.zeros((W,2,2)); r=rng.uniform(-1,3,(W,2)); sg=rng.integers(0,2,W)
C[:,0,1]=-rng.uniform(.2,4,W); C[:,1,0]=np.where(sg==0,rng.uniform(.2,3,W),-rng.uniform(.2,1.5,W))
C[:,0,0]=rng.uniform(-.7,.5,W); C[:,1,1]=rng.uniform(-.7,.5,W)
e=np.maximum(r,0)/(q-np.einsum('wii->wi',C)); inv=np.stack([r[:,0]+C[:,0,1]*e[:,1],r[:,1]+C[:,1,0]*e[:,0]],1)
phi=np.zeros((W,2,N))
for w in range(W):
    for i in range(2): a=rng.integers(0,N-1); p=rng.uniform(.3,.7); phi[w,i,a]=p; phi[w,i,a+1]=1-p
K=kern(C,N,W); res=[]
for first in (0,1):
    h=np.full((W,2,N),1e-6); h[:,first]=1.; x,lo,_,_=run(r,q,phi,K,5000,3000,h0=h); res.append(lo.min(1))
res=np.minimum(*res); m=inv.min(1); yes=m>.08; no=m<-.08
print('3 pairs: permanent',yes.sum(),'min window',res[yes].min(),'; not',no.sum(),'max window',res[no].max())
assert res[yes].min()>1e-9 and res[no].max()<1e-9
# 4. year class example: resident pair; +top predator (rescued); +second consumer (excluded); leak eps
def ex(third,eps):
    r=np.array([[2,-1,third[0]]],float); q=np.ones((1,3)); phi=np.zeros((1,3,3)); phi[0,:2,1]=1-eps; phi[0,:2,2]=eps; phi[0,2,0]=1
    K=np.zeros((1,3,3,3)); K[0,0,1,0]=-3; K[0,1,0,1]=1; K[0,2,third[1],0]=1; K[0,third[1],2,0]=-.05
    h=np.full((1,3,3),1e-3); h[0,0,1]=2; h[0,1,1]=1; h[0,2]=.01; C=K.sum(3)[0]
    x,lo,hi,lb=run(r,q,phi,K,8000,6000,h0=h); return x[0],np.linalg.solve(np.eye(3)-C,r[0]),lo[0]
for eps in (0,.001,.01):
    for nm,th in (('top',(-.4,1)),('second consumer',(-1.1,0))): x,e,lo=ex(th,eps); print('4',nm,eps,'avg',x.round(4),'eq',e.round(4),'win3 %.1e'%lo[2])
    
# 5. three competitors in a cycle, annual, lags: threshold al+be=2; and mixed ages
for al,be in ((.6,1.3),(.6,1.6)):
  for mixed in (0,1):
    W=20; C=np.broadcast_to(-np.array([[0,al,be],[be,0,al],[al,be,0]]),(W,3,3)).copy(); phi=np.zeros((W,3,N)); phi[:,:,0]=1
    if mixed:
        phi[:]=0
        for i,a in enumerate((0,1,3)): phi[:,i,a]=.7; phi[:,i,a+1]=.3
    x,lo,_,_=run(np.ones((W,3)),np.ones((W,3)),phi,kern(C,N,W),9000,3000,rng); print('5',al,be,'mixed' if mixed else 'annual','min window %.1e..%.1e'%(lo.min(),lo.min(1).max()))
print('sec',time.time()-t0)
