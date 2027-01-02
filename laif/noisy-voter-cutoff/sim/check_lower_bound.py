"""Exact tests on small graphs: Proposition 6, Lemma 7, Theorems 1, 2 and 5."""
import itertools, numpy as np
from scipy.linalg import expm
rng = np.random.default_rng(484)
def cyc(n): return [(i,(i+1)%n) for i in range(n)]
G = {"K2":(2,[(0,1)]),"P3":(3,[(0,1),(1,2)]),"K3":(3,cyc(3)),"star5":(5,[(0,i) for i in range(1,5)]),
     "star6":(6,[(0,i) for i in range(1,6)]),"C6":(6,cyc(6)),"K4":(4,list(itertools.combinations(range(4),2))),
     "prism":(6,[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]),"3K2":(6,[(0,1),(2,3),(4,5)])}
def build(n,E,q,th):
    nb=[[] for _ in range(n)]
    for a,b in E: nb[a].append(b); nb[b].append(a)
    N=q**n; X=np.array(list(itertools.product(range(q),repeat=n))); pw=q**np.arange(n-1,-1,-1)
    flip=np.empty((N,n,q),int)
    for v in range(n):
        for a in range(q): flip[:,v,a]=np.arange(N)+(a-X[:,v])*pw[v]
    L=np.zeros((N,N)); I=np.arange(N)
    for v in range(n):
        for a in range(q): np.add.at(L,(I,flip[:,v,a]),th/q)
        for w in nb[v]: np.add.at(L,(I,flip[I,v,X[:,w]]),(1-th)/len(nb[v]))
    L[I,I]-=L.sum(1)
    P=np.zeros((n,n))
    for v in range(n): P[v,nb[v]]=1/len(nb[v])
    return X,flip,L,P,max(map(len,nb))
def best(M,tries=12):
    """max over f in [0,1]^N and a_v of sum_v (M[v,a_v].f)^2, alternating; M: n x q x N"""
    n,q,N=M.shape; b=0
    # a maximiser is f = 1{u.M > 0} for some direction u, so start from random directions
    a0=rng.integers(q,size=(tries,n)); u=rng.normal(size=(tries,n))
    F=np.stack([(u[t]@M[np.arange(n),a0[t]]>0).astype(float) for t in range(tries)])
    for it in range(60):
        g=np.einsum('vaN,tN->tva',M,F); a=np.abs(g).argmax(2)
        val=(np.take_along_axis(g,a[:,:,None],2)[:,:,0]); s=(val**2).sum(1)
        if s.max()<=b*(1+1e-13) and it>3: break
        b=max(b,s.max())
        F=np.stack([(val[t]@M[np.arange(n),a[t]]>0).astype(float) for t in range(tries)])
    return b
tot=dict(p6=0,l7=0,th1=0,low=0,t5=0,var=0,brute=0,gap=0); gap=0; rows=[]
for name,(n,E) in G.items():
  for q in ((2,3) if n<=4 else (2,)):
    for th in (.1,.4,.8,1.):
        X,flip,L,P,D=build(n,E,q,th); N=len(X); I=np.arange(N)
        C0=1435*q*q*D*D/th**2; C1=C0/th
        assert abs(expm(-(1-th)*3*(np.eye(n)-P)).sum(0)).max()<=D+1e-12
        mu=expm(L*400/th)[0]; assert abs(mu@L).max()<1e-10
        H=expm(L*.5); Ps=[np.eye(N)]
        for k in range(40): Ps.append(Ps[-1]@H)     # time k/2
        k6=0; wx=None
        for k in (2,3,4,8,14):
            s=k/2
            for x in range(N):
                M=Ps[k][flip[x]]-Ps[k][x]
                r=best(M,120)*np.exp(th*s); assert r<=C0; tot['p6']+=1
                if r>k6: k6,wx=r,X[x]
        # brute force over all f (events) where N=8
        if N<=9:
            F=np.array(list(itertools.product((0.,1.),repeat=N)))
            for x in range(N):
                M=Ps[2][flip[x]]-Ps[2][x]
                ex=(np.abs(np.einsum('vaN,tN->tva',M,F)).max(2)**2).sum(1).max()
                al=best(M,120); assert al<=ex+1e-12 and ex*np.exp(th)<=C0; gap=max(gap,1-al/ex if ex>1e-14 else 0); tot['brute']+=1
        TV=np.array([.5*abs(A-mu).sum(1) for A in Ps])     # time x start
        nu=rng.dirichlet(np.ones(q),n); prod=np.prod([nu[v][X[:,v]] for v in range(n)],0)
        k1=0; cv=0; tight=9
        for j in range(0,20):
            for k in range(2,20,3):
                d=TV[j+k]; t,s=j/2,k/2
                ok=d>1e-9; r=((1-TV[j])*d**2*np.exp(th*s)/8)
                assert (r<=C1).all(); k1=max(k1,r.max()); tot['th1']+=N
                for x in (0,N-1,int(rng.integers(N))):
                    B=(Ps[j+k][x]>mu).astype(float); g=Ps[k]@B
                    v1=Ps[j][x]@g**2-(Ps[j][x]@g)**2; v2=mu@g**2-(mu@g)**2
                    cv=max(cv,max(v1,v2)*np.exp(th*s)); assert max(v1,v2)<=C1*np.exp(-th*s); tot['l7']+=1
                    if d[x]>1e-6: assert TV[j][x]>=1-4*(v1+v2)/d[x]**2-1e-9, (name,q,th,j,k,X[x],d[x],v1,v2,TV[j][x]); tot["var"]+=int(d[x]>1e-6)
                for start in (np.full(N,1/N),prod):
                    a=.5*abs(start@Ps[j]-mu).sum(); dd=.5*abs(start@Ps[j+k]-mu).sum()
                    assert a>=1-16*C1*np.exp(-th*s)/max(dd,1e-9)**2; tot['t5']+=1
        # spectral lower bound: S(t)>=n e^{-2(2-th)t}/(q^2 Delta); Var<=Delta S/(2 th); D>=1-4 Delta/(th S)
        for j in range(0,12):
            one=(X==1).astype(float); psi=Ps[j]@one-1/q; S=(psi**2).sum(1)
            assert (S>=n*np.exp(-2*(2-th)*j/2)/(q*q*D)*(1-1e-9)-1e-13).all()
            Y=psi@one.T; va=(Ps[j]*Y**2).sum(1)-(Ps[j]*Y).sum(1)**2; vm=(Y**2)@mu-(Y@mu)**2
            assert (np.maximum(va,vm)<=D*S/(2*th)*(1+1e-9)+1e-13).all(); tot['low']+=N
        # Theorem 5: pair gap at uniform start, and its Chebyshev variance budget
        for j in range(0,12):
            nbv=P.argmax(1); Y=(X==X[:,nbv]).sum(1).astype(float); un=Ps[j].mean(0)
            assert mu@Y-un@Y>=n*np.exp(-2*j/2)*(1-th)/(4*D)-1e-10
            assert max(un@Y**2-(un@Y)**2,mu@Y**2-(mu@Y)**2)<=4*D*D*n/th; tot['gap']+=1
        rows.append((name,q,th,k6,C0,k1,cv,C1,wx))
print("graph q theta | max e^{ts}sum (C0) | max (1-D(t))D(t+s)^2e^{ts}/8, max e^{ts}Var (C1) | worst x for Prop 6")
for r in rows: print("%-6s %d %.1f | %8.4f (%.1e) | %.4f %.4f (%.1e) | %s"%r)
print("asserts passed",tot,"largest relative shortfall of the alternating search against brute force %.1e"%gap)
# large n: m disjoint K2 (Delta=1), q=2, exact trinomial over (#11,#00,#mixed), start all-ones and all-mixed
from scipy.special import gammaln, xlogy
m=1200; A,B=np.meshgrid(np.arange(m+1),np.arange(m+1),indexing='ij'); ok=A+B<=m; A,B=A[ok],B[ok]; C=m-A-B
lc=gammaln(m+1)-gammaln(A+1)-gammaln(B+1)-gammaln(C+1)
for th in (.3,.8):
    _,_,L,_,_=build(2,[(0,1)],2,th); mu=expm(L*400)[0]
    tri=lambda p: np.exp(lc+xlogy(A,p[3])+xlogy(B,p[0])+xlogy(C,p[1]+p[2]))
    pm=tri(mu); ts=np.arange(0,40,.5)
    for nm,x in (("all ones",3),("all pairs 01",1)):
        d=np.array([.5*abs(tri(expm(L*t)[x])-pm).sum() for t in ts])
        keff=max((1-d[i])*d[k]**2*np.exp(th*(ts[k]-ts[i]))/8 for i in range(len(ts)) for k in range(i+2,len(ts)))
        C1=1435*4/th**3; assert keff<=C1
        tm=lambda e: ts[np.argmax(d<=e)]
        low=1-4*4*np.exp(2*(2-th)*ts)/(th*2*m); assert (d>=low-1e-9).all()
        print("K2 x %d theta %.1f %-13s tmix(.9)=%.1f tmix(.1)=%.1f  needed C1 %.3f (proved %.1e)  lower bound max %.3f"%(m,th,nm,tm(.9),tm(.1),keff,C1,low.max()))
