"""Praeger-Xu graphs C(2;r,s): twin-free for s >= 2, arc-transitive, ratio tau*/(2 tau0) and E T = j(r-j)+O(r)."""
import numpy as np, itertools
def graph(r,s):
    V=[(i,x) for i in range(r) for x in itertools.product((0,1),repeat=s)]; I={v:k for k,v in enumerate(V)}; n=len(V); A=np.zeros((n,n),int)
    for (i,x),k in I.items():
        for b in (0,1): l=I[(i+1)%r,x[1:]+(b,)]; A[k,l]=A[l,k]=1
    return V,I,A
def perms(V,I,r,s):
    flip=[np.array([I[i,tuple(x[t]^((i+t)%r==j) for t in range(s))] for i,x in V]) for j in range(r)]
    rot=np.array([I[(i+1)%r,x] for i,x in V]); ref=np.array([I[(-(i+s-1))%r,x[::-1]] for i,x in V]); return flip+[rot,ref]
for s in (1,2,3):
    for r in (4,5,6,9,16,30,60) if s<3 else (4,5,9,16,30,60,100):
        V,I,A=graph(r,s); n=len(V); assert (A.sum(0)==4).all()
        twin=len({tuple(a) for a in A})<n; assert twin==(s==1)
        P=perms(V,I,r,s)
        for p in P: assert (A[np.ix_(p,p)]==A).all()
        arcs={(0,int(np.nonzero(A[0])[0][0]))}; st=list(arcs)
        while st:
            a,b=st.pop()
            for p in P:
                q=(int(p[a]),int(p[b]))
                if q not in arcs: arcs.add(q); st.append(q)
        assert len(arcs)==4*n                        # arc-transitive
        K=np.linalg.inv(4*np.eye(n)-A+np.ones((n,n))/n); H=n*4/2*2*(K[0,0]-K[0])   # E_vT_0 = |E| R
        j=np.array([i for i,_ in V]); off=H-j*(r-j)
        print(s,r,n,'ratio %.4f'%(H.max()/H.mean()),'max |H-j(r-j)|/r %.3f'%(abs(off).max()/r), 'bound',4*s*2**s)
        assert H.mean()/H.max() <= 1-(r*r-1)/(12*H.max())+1e-9          # Theorem 3(a), tau* = 2 max H
        assert off.min()>-1e-6 and abs(off).max()<=4*s*n+1e-6
