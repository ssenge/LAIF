# fluid conflict test: w = dual "workload" vectors of the fixed-M automaton.
import sys,time,numpy as np,itertools
from scipy.optimize import linprog
from scipy.sparse import lil_matrix,csr_matrix,hstack,vstack
def build(M):
    jobs=[(s,o) for s in range(1,M) for o in range(1,M-s+1)]
    def ok(st): # st tuple of (usage now, rounds left incl. now)
        for d in range(max([r for _,r in st],default=0)):
            if sum(v+d for v,r in st if r>d)>M: return False
        return True
    idx={():0};L=[()];E=[]
    i=0
    while i<len(L):
        st=L[i]
        nx=tuple(sorted((v+1,r-1) for v,r in st if r>1)); cand=[(nx,-1)]
        for j,(s,o) in enumerate(jobs):
            t=tuple(sorted(st+((s+1,o),)))
            if ok(t): cand.append((t,j))
        for t,j in cand:
            if t not in idx: idx[t]=len(L);L.append(t)
            E.append((i,idx[t],j))
        i+=1
    return jobs,L,E
def main(M,tl,seed=0):
    t0=time.time();rng=np.random.default_rng(seed)
    jobs,L,E=build(M);J=len(jobs);S=len(L)
    print('M',M,'types',J,'states',S,'edges',len(E),flush=True)
    # flow LP: conservation B x=0, starts C x, time c x
    r=[];c=[];v=[];cr=[];cc=[];cost=np.zeros(len(E))
    for k,(a,b,j) in enumerate(E):
        r+=[a,b];c+=[k,k];v+=[-1,1]
        if j>=0: cr.append(j);cc.append(k)
        else: cost[k]=1
    B=csr_matrix((v,(r,c)),shape=(S,len(E)));C=csr_matrix((np.ones(len(cr)),(cr,cc)),shape=(J,len(E)))
    W={}
    while time.time()-t0<tl*0.4 and len(W)<60:
        q=10.0**rng.uniform(-3,1,J)*(1+0*rng.random(J))
        res=linprog(cost,A_ub=-C,b_ub=-q,A_eq=B,b_eq=np.zeros(S),method='highs')
        w=np.round(-res.ineqlin.marginals,6);W[tuple(w)]=1
    W=[np.array(w) for w in W];print('workloads',len(W),round(time.time()-t0,1),flush=True)
    if len(W)<5:
        for w in W: print({jobs[i]:float(w[i]) for i in range(J)})
    A=vstack([C,csr_matrix(cost)])
    def serve(obj,u,T,extraA=None,extrab=None):
        return linprog(-(C.T@obj),A_ub=A,b_ub=np.append(u,T),A_eq=B,b_eq=np.zeros(S),method='highs')
    best=(0,);cnt=0
    while time.time()-t0<tl:
        sup=rng.choice(J,size=rng.integers(1,4),replace=False);u=np.zeros(J);u[sup]=rng.integers(1,7,len(sup))
        T=float(rng.integers(1,9));w1,w2=[W[i] for i in rng.choice(len(W),2,replace=False)] if len(W)>1 else (W[0],W[0])
        g1=-serve(w1,u,T).fun;g2=-serve(w2,u,T).fun;g=-serve(w1+w2,u,T).fun;cnt+=1
        d=(g1+g2-g)/T
        if d>best[0]+1e-6:
            best=(d,);print('conflict',round(d,4),{jobs[i]:float(u[i]) for i in sup},'T',T);
            for w in (w1,w2): print('   w',{jobs[i]:float(round(w[i],3)) for i in range(J)},flush=True)
    print('tests',cnt,'best',best)
main(int(sys.argv[1]),float(sys.argv[2]))
