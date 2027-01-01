"""Majority dynamics run from the definition on finite truncations: explicit edge list, X_{t+1}(v)=sgn(sum over neighbours)."""
import numpy as np, scipy.sparse as sp, sys
def build(b,sizes,levels):
    """sizes=(c,y,d); D-levels 0..levels-1; bottom D has no children. Returns A, list of D-clusters (vertex arrays) per level, and C,Y above"""
    c,y,d=sizes; n=0; E=[]; L=[]; parent=None
    for l in range(levels):
        m=b**l
        C=n+np.arange(m*c).reshape(m,c); n+=m*c
        Y=n+np.arange(m*y).reshape(m,y); n+=m*y
        D=n+np.arange(m*d).reshape(m,d); n+=m*d
        for P,Q in ((C,Y),(Y,D)):
            E.append(np.stack([np.repeat(P,Q.shape[1],1).ravel(),np.tile(Q,(1,P.shape[1])).ravel()]))
        if l: 
            P=np.repeat(L[-1][2],b,0)
            E.append(np.stack([np.repeat(P,c,1).ravel(),np.tile(C,(1,d)).ravel()]))
        L.append((C,Y,D))
    i,j=np.concatenate(E,1)
    A=sp.csr_matrix((np.ones(len(i),np.int32),(i,j)),(n,n)); A=(A+A.T).tocsr()
    assert A.max()==1 and A.diagonal().sum()==0
    return A,L
def run(b,sizes,levels,seeds,T):
    A,L=build(b,sizes,levels); deg=np.asarray(A.sum(1)).ravel()
    c,y,d=sizes
    assert set(deg[L[1][0].ravel()])=={y+d} and set(deg[L[0][0].ravel()])=={y}
    assert set(deg[L[0][1].ravel()])=={c+d} and set(deg[L[0][2].ravel()])=={b*c+y}
    assert (b*c+y)%2==1==(y+d)%2==(c+d)%2
    fl={}
    for s in range(seeds):
        rng=np.random.default_rng(1000+s); X=[rng.choice(np.array([-1,1],np.int32),A.shape[0])]
        for t in range(T): 
            z=A@X[-1]
            inner=np.ones(len(z),bool); inner[L[-1][2].ravel()]=False
            assert (z[inner]!=0).all()
            X.append(np.where(z>0,1,-1).astype(np.int32)) # bottom degree y is odd too
        X=np.array(X)
        for l in range(levels-1):
            C,Y,D=L[l]
            for K in (C,Y,D): assert (X[1:][:,K]==X[1:][:,K[:,:1]]).all()
            Dt=X[:,D[:,0]]; Yt=X[:,Y[:,0]]; Ct=X[:,C[:,0]]
            assert (Yt[2:]==Dt[1:-1]).all() and (Ct[2:]==Yt[1:-1]).all()
            ch=X[:,L[l+1][2][:,0]].reshape(T+1,-1,b).sum(2)
            for t in range(3,T): assert (Dt[t+1]==np.sign(c*ch[t-2]+y*Dt[t-1])).all()
            valid=1+3*(levels-1-l)-1   # D at level l is untouched by the truncation up to this time
            for s0 in range(1,valid+1):
                for j in range(1,(valid-s0)//2+1):
                    fl.setdefault((l,s0,j),[]).append((Dt[s0]!=Dt[s0+2*j]).mean())
    print(b,sizes,levels,"n=",A.shape[0],"maxdeg",deg.max())
    for k,v in sorted(fl.items()): print("  level,s,lag",k,"flip %.3f +- %.3f"%(np.mean(v),np.std(v)/len(v)**.5), "samples",len(v)*b**k[0])
run(20,(1,3,2),4,15,14)
run(400,(1,3,2),3,4,9)
run(38,(3,5,4),4,5,14)
