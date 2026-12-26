# exact Bernstein certificate: P >= 0 on a box, by bisection; integer arithmetic only.
import sympy as sp
from fractions import Fraction as Fr
from math import comb
from functools import reduce
import itertools
def tens(P,vs):
    P=sp.Poly(sp.expand(P),*vs); dg=P.degree_list(); T={}
    for m,c in P.terms(): T[m]=Fr(int(c.p),int(c.q))
    return dg,T
def bern(P,vs,box):
    """Bernstein coefficients (flat list, scaled to integers) of P on the box"""
    dg,T=tens(P,vs)
    for ax,(lo,hi) in enumerate(box):
        lo,hi=Fr(lo),Fr(hi); n=dg[ax]; N={}
        for m,c in T.items():       # x = lo+(hi-lo)t, then monomial -> Bernstein
            k=m[ax]
            for j in range(k+1):
                v=c*comb(k,j)*lo**(k-j)*(hi-lo)**j
                if v:
                    q=m[:ax]+(j,)+m[ax+1:]; N[q]=N.get(q,0)+v
        T={}
        for m,c in N.items():
            j=m[ax]
            for i in range(j,n+1):
                q=m[:ax]+(i,)+m[ax+1:]; T[q]=T.get(q,0)+c*Fr(comb(i,j),comb(n,j))
    L=1
    for c in T.values(): L=L*c.denominator//__import__('math').gcd(L,c.denominator)
    for m in itertools.product(*[range(n+1) for n in dg]): T.setdefault(m,Fr(0))
    return dg,{m:int(c*L) for m,c in T.items()}
def split(dg,T,ax):
    n=dg[ax]; A={};B={}
    for m in itertools.product(*[range(d+1) if a!=ax else (0,) for a,d in enumerate(dg)]):
        row=[T[m[:ax]+(i,)+m[ax+1:]]<<n for i in range(n+1)]
        for i in range(n+1):
            A[m[:ax]+(i,)+m[ax+1:]]=row[0]; B[m[:ax]+(n-i,)+m[ax+1:]]=row[-1]
            row=[(row[j]+row[j+1])//2 for j in range(len(row)-1)]   # exact: factor 2^n carried
    return A,B
def certify(P,vs,box,maxbox=3000,maxdepth=40,skip=None):
    dg,T=bern(P,vs,box); st=[(T,0,[list(map(Fr,b)) for b in box])]; done=0
    while st:
        T,dep,bx=st.pop()
        if skip and skip(bx): continue
        if min(T.values())>=0: done+=1; continue
        for c in itertools.product(*[(0,n) for n in dg]):
            if T[c]<0: return False,done,[str(float(b[1] if ci else b[0])) for ci,b in zip(c,bx)]
        if dep>=maxdepth or done+len(st)>maxbox: return None,done,[(float(a),float(b)) for a,b in bx]
        # split the axis with the largest variation of coefficients
        best=max(range(len(vs)),key=lambda a:(sum(abs(T[m]-T[m[:a]+(m[a]+1,)+m[a+1:]]) for m in T if m[a]<dg[a]) if dg[a] else -1))
        A,B=split(dg,T,best); lo,hi=bx[best]; mid=(lo+hi)/2
        b1=[list(b) for b in bx];b1[best]=[lo,mid];b2=[list(b) for b in bx];b2[best]=[mid,hi]
        st+=[(A,dep+1,b1),(B,dep+1,b2)]
    return True,done,None
if __name__=='__main__':
    x,y=sp.symbols('x y')
    assert certify(x**2-x+sp.Rational(26,100),[x],[(0,1)])[0] is True
    assert certify(x**2-x+sp.Rational(24,100),[x],[(0,1)])[0] is False
    assert certify(x**2+y**2-x*y+sp.Rational(1,100),[x,y],[(0,1),(0,1)])[0] is True
    print('ok')
