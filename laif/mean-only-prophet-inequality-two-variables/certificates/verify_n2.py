#!/usr/bin/env python3
"""Exact verification of the two horizon-two certificates (rational arithmetic, standard library only).
usage: python verify_n2.py cert_n2_lower.json cert_n2_upper.json"""
import json,sys
from fractions import Fraction as F
def lower(path):
    C=json.load(open(path)); t=[F(s) for s in C['t']]; a=[F(s) for s in C['a']]; L=F(C['target']); n=len(t)-1
    assert t[0]==0 and a[0]==0 and a[-1]==1 and len(a)==n+1
    assert all(t[i]<t[i+1] and a[i]<=a[i+1] for i in range(n))
    d=[t[i+1]-t[i] for i in range(n)]; f=[(a[i+1]-a[i])/d[i] for i in range(n)]
    P=C['pieces']; assert F(P[0]['lo'])==0 and F(P[-1]['hi'])==1 and all(P[k]['hi']==P[k+1]['lo'] for k in range(len(P)-1))
    worst=None
    for p in P:
        lo,hi,lam=F(p['lo']),F(p['hi']),F(p['lam']); u=[F(s) for s in p['u']]; assert lo<hi and len(u)==n and min(u)>=0
        m=F(0)
        for i in range(n):          # m(t_i+s)=m(t_i)+b s+f s^2, must be >=0 on the cell
            b=u[i]-1+a[i]+(t[i]+lam)*f[i]; ends=[d[i]]
            if f[i]>0 and 0<-b/(2*f[i])<d[i]: ends.append(-b/(2*f[i]))
            for s in ends: assert m+b*s+f[i]*s*s>=0
            m+=b*d[i]+f[i]*d[i]**2
        for al in (lo,hi):
            c=1-al/2; v=c-lam*al-sum(d[i]*(u[i]**2/(4*c) if u[i]<=2*c else u[i]-c) for i in range(n))
            assert v>=L; worst=v if worst is None else min(worst,v)
    return L,worst,len(P),n
def upper(path):
    C=json.load(open(path)); x=[F(s) for s in C['x']]; W=[F(s) for s in C['weights']]; q=C['den']
    assert x[0]==0 and all(x[i]<x[i+1] for i in range(len(x)-1)) and x[-1]<=1 and min(W)>=0 and sum(W)==1
    const=F(0); co=[F(0)]*len(x)
    for w,l in zip(W,C['laws']):
        assert len(l)==len(x) and min(l)>=0 and sum(l)==q
        p=[F(v,q) for v in l]; M=F(0); cum=F(0)
        for v,pi in zip(x,p): M+=v*((cum+pi)**2-cum**2); cum+=pi
        assert M<1
        mean=sum(v*pi for v,pi in zip(x,p)); h=1-M; mu=mean+h/2
        const+=w*(mu+h/2)
        for i in range(len(x)): co[i]+=w*p[i]*(x[i]-mu)
    return const+sum(c for c in co if c>0),len(W)
if __name__=='__main__':
    L,w,k,n=lower(sys.argv[1]); print('lower certificate valid: value >=',L,'=',float(L),'; least endpoint value',float(w),'; pieces',k,'cells',n)
    U,k=upper(sys.argv[2]); print('upper certificate valid: value <= U with U =',float(U),'laws',k,'; U < 0.8527:',U<F(8527,10000)); assert U<F(8527,10000)
    # full information value (2+sqrt2)/4 > U  and 5/6 < L
    assert 4*U-2>0 and (4*U-2)**2<2 and L>F(5,6); print('5/6 < L and U < (2+sqrt 2)/4: True')
