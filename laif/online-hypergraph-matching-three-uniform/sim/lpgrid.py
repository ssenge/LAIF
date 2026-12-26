"""Fixed-sequence LP with non-uniform levels 0<y_1<..<y_m=Q (integers, weight y_j-y_{j-1}) and price set P (integers).
usage: lpgrid.py Q ratioY ratioP [cap fraction] [method] [tl]; grids = integers, steps max(1, (ratio-1)*value)
Valid for any grid; Lambda printed is normalised by sum z = Q (same scale as lpfixed.py: rho_3 <= 1/Lambda)."""
import sys,time,numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
Q=int(sys.argv[1]);ry=float(sys.argv[2]);rp=float(sys.argv[3]);cap=float(sys.argv[4]) if len(sys.argv)>4 else .37
meth=sys.argv[5] if len(sys.argv)>5 else "highs-ipm";tl=float(sys.argv[6]) if len(sys.argv)>6 else 50
def grid(top,r):
    g=[0]
    while g[-1]<top: g.append(min(top,g[-1]+max(1,int((r-1)*g[-1]))))
    return np.array(g)
t0=time.time();Ys=grid(Q,ry);P=grid(int(cap*Q),rp);wt=np.diff(Ys);Ys=Ys[1:];m=len(Ys);p=len(P)-1
tr=[]
for j,Y in enumerate(Ys):
    a,b=[x.ravel() for x in np.meshgrid(np.arange(p+1),np.arange(p+1),indexing="ij")]
    k=a<=b;a=a[k];b=b[k];c=np.searchsorted(P,Y-P[a]-P[b]);c=np.maximum(c,0)
    k=(c<=p)&(c>=b);a,b,c=a[k],b[k],c[k]
    # triples whose third entry would be below b appear with another ordering, except rounding cases (skipped: only weakens the LP)
    tr.append(np.c_[np.full(len(a),j),a,b,c])
T=np.concatenate(tr);n=len(T);I=[];J=[];V=[]
for c in (1,2,3):
    k=T[:,c]>0;I.append(T[k,0]*p+T[k,c]-1);J.append(np.nonzero(k)[0]);V.append(np.ones(k.sum()))
Y,v=[x.ravel() for x in np.meshgrid(np.arange(m),np.arange(1,p+1),indexing="ij")];r=Y*p+v-1
I.append(r);J.append(n+r);V.append(np.ones(len(r)))
k=v>1;I.append(r[k]-1);J.append(n+r[k]);V.append(-np.ones(k.sum()))
I.append(r);J.append(n+m*p+v-1);V.append(-np.ones(len(r)))
N=n+m*p+p;A=coo_matrix((np.concatenate(V),(np.concatenate(I),np.concatenate(J))),shape=(m*p,N)).tocsr()
c=np.zeros(N);c[:n]=-wt[T[:,0]]/Q;e=np.zeros((1,N));e[0,n+m*p:]=P[1:]/Q
s=linprog(c,A_ub=A,b_ub=np.zeros(m*p),A_eq=e,b_eq=[1.],method=meth,options=dict(time_limit=tl))
if s.x is None: print("Q",Q,ry,rp,"no solution",N,round(time.time()-t0,1));sys.exit()
x=np.maximum(s.x,0);iv=x[n+m*p:];k=x[:n]>1e-10
print("Q",Q,"levels",m,"prices",p,"cols",N,"Lambda",-s.fun,"rho<=",-1/s.fun,"max price",P[1:][iv>1e-9].max()/Q,"t",round(time.time()-t0,1),flush=True)
np.savez_compressed("lpgrid_last.npz",Q=Q,Y=Ys[T[k,0]],T=P[T[k,1:]],q=x[:n][k],i=iv,P=P[1:],Ys=Ys)
