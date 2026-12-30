"""Exact check of the family of the theorem (stated for integer R>=5), here for R from 9 to 100: c=R jobs of length 1, 2R jobs of length R^2/2, n=3R, 
Plan: common level h=1/R^2 for waiting jobs; at completion R+1 job R+2 has service 1."""
from core import *
for R in list(range(9,31))+[40,60,80,100]:
    h=F(1,R*R); n=3*R; Y=F(R*R,2); y=[F(1)]*R+[Y]*(2*R); U=[]
    for i in range(1,n+1):
        u=y[:i]+[h]*(n-i)
        if i==R+1: u[i]=F(1)
        U.append(u)
    P=Phi(y); b=check_plan(U,y,R)-P; g,st=greedy(y,R); g-=P
    l=st[R][1][-1]; m=2*R-1
    assert b==F(9,2)-F(3,2*R)+1-h and b<F(11,2)
    assert l*m>=F(2*R+1,2*(2*R-1)) and g>=l*m*R>F(R,2) and g/b>F(R,11)
    if R in(9,10,20,30,40,60,80,100): print(R,n,"greedy extra",round(float(g),4),"plan extra",round(float(b),4),"ratio>=",round(float(g/b),4),"R/11",round(R/11,3),flush=True)
