"""Decoupled LP for the fixed-sequence bound (static prices), single file, Python 3 + numpy + scipy.
Lambda_L = max sum_{Y=1..L} mu_Y(i), sum v i_v = 1, mu_Y = max fractional matching by triples with price sum >= Y (price 0 free).
Per level only triples with sum exactly Y are used, plus downgrade arcs v -> v-1 (a vertex may be used below its price).
usage: lpfixed.py L cap [method] [time limit]   (cap = largest price; any cap gives a valid bound)
Writes lp_L.npz (i, triples, amounts). 1/Lambda (printed) is a float; valid bounds come from verify_instance.py."""
import sys,time,numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
L=int(sys.argv[1]);C=min(int(sys.argv[2]),L);meth=sys.argv[3] if len(sys.argv)>3 else "highs-ipm";tl=float(sys.argv[4]) if len(sys.argv)>4 else 50
t0=time.time();tr=[]
for Y in range(1,L+1):
    for a in range(Y//3+1):
        b=np.arange(a,(Y-a)//2+1);c=Y-a-b;k=c<=C
        if k.any(): tr.append(np.c_[np.full(k.sum(),Y),np.full(k.sum(),a),b[k],c[k]])
T=np.concatenate(tr);n=len(T);R=lambda Y,v:(Y-1)*C+v-1
# rows (Y,v): use(Y,v) + down(Y,v) - down(Y,v+1) - i_v <= 0
I=[];J=[];V=[]
for c in (1,2,3):
    k=T[:,c]>0;I.append(R(T[k,0],T[k,c]));J.append(np.nonzero(k)[0]);V.append(np.ones(k.sum()))
Y,v=[x.ravel() for x in np.meshgrid(np.arange(1,L+1),np.arange(1,C+1),indexing="ij")]
I.append(R(Y,v));J.append(n+R(Y,v));V.append(np.ones(len(v)))
k=v>1;I.append(R(Y[k],v[k]-1));J.append(n+R(Y[k],v[k]));V.append(-np.ones(k.sum()))
I.append(R(Y,v));J.append(n+L*C+v-1);V.append(-np.ones(len(v)))
m=n+L*C+C
A=coo_matrix((np.concatenate(V),(np.concatenate(I),np.concatenate(J))),shape=(L*C,m)).tocsr()
c=np.zeros(m);c[:n]=-1;e=np.zeros((1,m));e[0,n+L*C:]=np.arange(1,C+1)
s=linprog(c,A_ub=A,b_ub=np.zeros(L*C),A_eq=e,b_eq=[1.],method=meth,options=dict(time_limit=tl))
if s.x is None: print("L",L,"cap",C,"no solution",s.message[:80],round(time.time()-t0,1));sys.exit()
x=np.maximum(s.x,0);k=x[:n]>1e-10;iv=x[n+L*C:]
print("L",L,"cap",C,"cols",m,"status",s.status,"Lambda",-s.fun,"rho<=",-1/s.fun,"max price used",int(np.nonzero(iv>1e-9)[0].max())+1,"nnz",int(k.sum()),"t",round(time.time()-t0,1),flush=True)
np.savez_compressed(f"lp_{L}.npz",i=iv,T=T[k],q=x[:n][k])
if L<=60: print({a+1:round(b*L,4) for a,b in enumerate(iv) if b>1e-9})
