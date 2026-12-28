"""Set-function form.  v: subsets of [n] -> [0,1], v(0)=0, v(full)=1.
T_i = largest convex function on [0,1], slopes in [0,1], T_i(v(A)) <= v(A+i) for all A not containing i.
Emax(v) = sum_i T_i-excess + int_0^1 (1 - prod T_i') ;  C_n = inf 1/Emax."""
from fractions import Fraction
def pieces(v,i,n):
    """breakpoints xs (0..1) and slopes of T_i, and r_i = min marginal"""
    d={}
    for A in range(1<<n):
        if not A>>i&1:
            x=v[A];y=v[A|1<<i]
            if x not in d or y<d[x]: d[x]=y
    r=min(y-x for x,y in d.items())
    y0=min(d.values())
    # value at 0 is min y (nondecreasing), value at 1 is 1+r (slope <=1)
    d[0*r]=y0; d[0*r+1]=1+r
    h=[]
    for p in sorted(d.items()):
        while len(h)>1 and (h[-1][1]-h[-2][1])*(p[0]-h[-1][0])>=(p[1]-h[-1][1])*(h[-1][0]-h[-2][0]): h.pop()
        h.append(p)
    return h,r
def emax(v,n):
    hs=[];R=0
    for i in range(n):
        h,r=pieces(v,i,n);hs.append(h);R+=r
    xs=sorted({p[0] for h in hs for p in h})
    idx=[0]*n;tot=0
    sl=[[(b[1]-a[1])/(b[0]-a[0]) for a,b in zip(h,h[1:])] for h in hs]
    for a,b in zip(xs,xs[1:]):
        pr=1
        for i in range(n):
            while hs[i][idx[i]+1][0]<=a: idx[i]+=1
            pr=pr*sl[i][idx[i]]
        tot+=(b-a)*(1-pr)
    return tot+R
