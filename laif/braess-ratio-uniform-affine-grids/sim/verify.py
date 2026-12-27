# Independent check of the optimum of exact.py: rebuild the flow, then test it as a Wardrop equilibrium by shortest-path DP
# in the network with the chord (exact), and recompute both costs from scratch. Then a dense float sweep over all chords and y.
import sys, numpy as np
from fractions import Fraction as Q
import exact, scan
for s in sys.argv[1:]:
    m,n=map(int,s.split('x'));V,E=exact.grid(m,n);R,_,_,_,_,B,f=exact.best(m,n);assert f==0
    val,(iu,ju),(iv,jv),y,z=B;u=iu*(n+1)+ju;v=iv*(n+1)+jv;D=iv+jv-iu-ju;b=z/D
    def eq(y,chord):
        r=[Q(0)]*V;r[0]=Q(1);r[-1]=Q(-1);r[u]-=y;r[v]+=y
        F=exact.newton(V,E,frozenset(range(len(E))),r);p=exact.fill(V,E,exact.solveF(V,E,F,[r])[0])
        x=[max(Q(0),p[a]-p[c]) for a,c in E]
        d=[Q(0)]*V
        for (a,c),q in zip(E,x):d[a]+=q;d[c]-=q
        assert d==r and 0<=y<=1
        arcs=[(a,c,q+b) for (a,c),q in zip(E,x)]+([(u,v,Q(0))] if chord else [])
        key=lambda w:w//(n+1)+w%(n+1)          # topological since D>0
        dist={0:Q(0)}
        for w in sorted(range(V),key=key):
            for a,c,l in arcs:
                if a==w and w in dist and (c not in dist or dist[w]+l<dist[c]):dist[c]=dist[w]+l
        tot=sum(q*(q+b) for q in x);assert tot==dist[V-1],'not an equilibrium'
        return tot
    T0=eq(Q(0),False);T1=eq(y,True);assert T1/T0-1==val
    R2,top,bad,st=scan.scan(m,n,list(np.linspace(.02,.98,49)),tl=25)
    print(s,'equilibria verified; beta=',b if len(str(b))<30 else float(b),'T0,T1=%.6f %.6f'%(T0,T1),'exact %.7f'%val,'sweep max %.7f'%top[0][0],st,'unconverged',bad,flush=True)
    assert top[0][0]<=float(val)+1e-7
