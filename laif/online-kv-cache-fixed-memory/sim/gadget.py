# usage: python gadget.py M seconds fluid.py (fluid.py defines build)
# two-stream freeloading gadgets: S1 lets P ride free but not Q, S2 lets Q ride free but not P
import sys,time,itertools,numpy as np,re
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
src=open(sys.argv[3]).read();exec(src[src.index('def build'):src.index('def main')])
M=int(sys.argv[1]);tl=float(sys.argv[2]);t0=time.time()
jobs,L,E=build(M);J=len(jobs);S=len(L)
r=[];c=[];v=[];cr=[];cc=[];cost=np.zeros(len(E))
for k,(a,b,j) in enumerate(E):
    r+=[a,b];c+=[k,k];v+=[-1,1]
    if j>=0: cr.append(j);cc.append(k)
    else: cost[k]=1
B=csr_matrix((v,(r,c)),shape=(S,len(E)));C=csr_matrix((np.ones(len(cr)),(cr,cc)),shape=(J,len(E)))
def f(q): return linprog(cost,A_ub=-C,b_ub=-q,A_eq=B,b_eq=np.zeros(S),method='highs').fun
I=np.eye(J);fr={};out=[]
for size in (1,2):
    for s in itertools.combinations_with_replacement(range(J),size):
        if time.time()-t0>tl: break
        q=sum(I[i] for i in s);b=f(q)
        F=frozenset(j for j in range(J) if f(q+0.01*I[j])<b+1e-7)
        for s2,F2 in fr.items():
            for P in F-F2:
                for Q in F2-F:
                    if f(I[P]/f(I[P])+I[Q]/f(I[Q]))>1+1e-6:
                        out.append((len(s)+len(s2),[jobs[i] for i in s],[jobs[i] for i in s2],jobs[P],jobs[Q],round(f(I[P]/f(I[P])+I[Q]/f(I[Q])),3)))
        fr[s]=F
out.sort(key=lambda x:x[0]);print('M',M,'streams',len(fr),'gadgets',len(out),'t',round(time.time()-t0))
for o in out[:4]: print(' S1',o[1],'S2',o[2],'P',o[3],'Q',o[4],'burst f',o[5])
