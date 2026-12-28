# All orderings of the 14 sets (dynamic programme over all 2^14 subsets), real point sets, exact fractions.
from fractions import Fraction as Q
from itertools import product
def best(n,val,levels=None):
    F=[val(S) for S in range(1<<n)];O=[max(F[S] for S in range(1<<n) if bin(S).count('1')==k) for k in range(n+1)]
    V=[0]*(1<<n);V[0]=Q(10)
    for S in range(1,1<<n):
        k=bin(S).count('1');v=max(V[S&~(1<<e)] for e in range(n) if S>>e&1)
        V[S]=min(v,Q(F[S])/O[k]) if levels is None or k in levels else v
    return 1/V[-1],O
pts=list(product(range(4),range(9),range(5)))
sets=[[l==0 for i,j,l in pts]]+[[i==r and l<=2 for i,j,l in pts] for r in range(4)]+[[j==c for i,j,l in pts] for c in range(9)]
masks=[sum(1<<t for t,x in enumerate(s) if x) for s in sets];print('sizes',[bin(x).count('1') for x in masks])
def cov(S):
    u=0
    for e in range(14):
        if S>>e&1:u|=masks[e]
    return bin(u).count('1')
r,O=best(14,cov);print('Theorem 1, best ratio over all orderings, all k:',r,float(r),'OPT',O);print('only k=1,4,9:',best(14,cov,{1,4,9})[0],flush=True)
r=Q(775211988,10**9);P=lambda r:36*r**3-20*r**2-10*r+3
print('poly signs',float(P(r-Q(1,10**9))),float(P(r+Q(1,10**9))),'1/r',float(1/r))
a=1/(12*r*r-2);b=4*r*a;W=[a,b-a,1-b]
def wcov(S):
    A=S&1;t=Q(0)
    for i in range(4):
        for j in range(9):
            C=S>>(5+j)&1;B=S>>(1+i)&1;t+=1 if C else b if B else a if A else 0
    return t/36
x,O=best(14,wcov);print('Theorem 2, rational r with 9 digits, best ratio, all k:',float(x),'OPT',[round(float(o),5) for o in O]);print('only k=1,4,9:',float(best(14,wcov,{1,4,9})[0]),flush=True)
