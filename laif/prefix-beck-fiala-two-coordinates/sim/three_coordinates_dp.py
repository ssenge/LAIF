# Own exact check of the three-coordinate family: value = smallest integer box T/q with a signing keeping all prefixes inside.
import numpy as np, sys
from fractions import Fraction as F
def seq(q,u,g,c,L,K):
    s=(q-g)//2; assert (q-g)%2==0
    d=(q-u,-u,0); d2=tuple(round((q-0)*0)+ (x*(q-c))//q if (x*(q-c))%q==0 else None for x in d)
    assert None not in d2
    v=(s,0,0); out=[v]
    B=[d,d2]*L
    out+=B
    for k in range(1,K+1):
        out.append((q-g,0,(-g if k%2==1 else g))); out+=B
    assert all(sum(map(abs,x))<=q for x in out)
    return out
def value(S,q):
    for T in range(1,2*q+1):
        n=2*T+1; A=np.zeros((n,n,n),bool); A[T,T,T]=True
        for (a,b,cc) in S:
            N=np.zeros_like(A)
            for e in (1,-1):
                dx,dy,dz=e*a,e*b,e*cc
                if max(abs(dx),abs(dy),abs(dz))>=n: continue
                src=tuple(slice(max(0,-dd),n-max(0,dd)) for dd in (dx,dy,dz))
                dst=tuple(slice(max(0,dd),n-max(0,-dd)) for dd in (dx,dy,dz))
                N[dst]|=A[src]
            A=N
            if not A.any(): break
        else:
            return F(T,q)
    return None
for (q,u,g,c,L,K) in [(16,12,4,8,4,8),(32,28,4,8,8,16)]:
    S=seq(q,u,g,c,L,K); U=F(u,q);G=F(g,q);C=F(c,q);s=(1-G)/2
    M=min(2,3*U*s+U*(1-U)*(2-C)); print(q,len(S),'value',value(S,q),'bound M',M,float(M))
