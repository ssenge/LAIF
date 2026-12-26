"""Exact upper bound, valid for EVERY learner with k samples per variable, free order, n=2 (standard library only).
Values 2^i * eta^(-j), eta -> 0, rules invariant under common rescaling (see proof.md). Weak duality:
bound = max over invariant rules of sum_i y_i * (reward_i / max_i), evaluated class by class."""
import json, sys, itertools
from fractions import Fraction as F
def bound(C):
    k=C['k']; J=C['J']; V=[(j,i) for j in range(J) for i in range(C['I'])]; nV=len(V)
    val=[F(2)**i if j==J-1 else F(0) for j,i in V]
    def canon(s0,s1,x=None):
        top=max(list(s0)+list(s1)+([x] if x is not None else [])); f=lambda v:(v[0]-top[0],v[1]-top[1])
        return (tuple(sorted(map(f,s0))),tuple(sorted(map(f,s1))),None if x is None else f(x))
    GL={}; GZ={}; const=F(0); tot=sum(F(c['y']) for c in C['cuts'])
    for c in C['cuts']:
        p=[F(a) for a in c['p']]; q=[F(a) for a in c['q']]; m0,m1=F(c['m0']),F(c['m1']); y=F(c['y'])/tot
        assert sum(p)==1==sum(q) and min(p+q+[m0,m1,y])>=0
        e0=sum(a*b for a,b in zip(p,val)); e1=sum(a*b for a,b in zip(q,val))
        E=m0+m1+sum(p[a]*q[b]*max(val[a],val[b]) for a in range(nV) for b in range(nV)); w=y/E
        const+=w*(e0+m0+m1)
        P0=[a for a in range(nV) if p[a]]; P1=[a for a in range(nV) if q[a]]
        for t0 in itertools.product(P0,repeat=k):
            for t1 in itertools.product(P1,repeat=k):
                T=w
                for a in t0: T*=p[a]
                for a in t1: T*=q[a]
                s0=[V[a] for a in t0]; s1=[V[a] for a in t1]; L=canon(s0,s1)[:2]
                GL[L]=GL.get(L,0)+T*(e1-e0)
                for x in P0:
                    z=(L,canon(s0,s1,V[x])); GZ[z]=GZ.get(z,0)+T*p[x]*(val[x]-e1-m1)
                L2=(L[1],L[0])
                for x in P1:
                    z=(L2,canon(s1,s0,V[x])); GZ[z]=GZ.get(z,0)+T*q[x]*(val[x]-e0-m0)
    # gain of putting mass lam on class L (open first label): lam*(GL + sum of positive parts); lam(L)+lam(swap L)=1
    g=dict(GL)
    for (L,_),v in GZ.items():
        g.setdefault(L,F(0))
        if v>0: g[L]+=v
    b=const; seen=set()
    for L in g:
        S=(L[1],L[0])
        if L in seen: continue
        seen|={L,S}
        b+= g[L]/2 if L==S else max(g[L],g.get(S,F(0)))
    return b
if __name__=='__main__':
    C=json.load(open(sys.argv[1])); b=bound(C); print(sys.argv[1],'k =',C['k'],'instances',len(C['cuts']),'every learner has ratio <=',float(b),'<4/5:',b<F(4,5))
