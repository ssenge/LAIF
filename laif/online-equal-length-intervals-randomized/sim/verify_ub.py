"""Exact (Fraction) check of an upper-bound certificate, conditions (C0), (C1) and (C3) of the README. python verify_ub.py ub_36.json"""
import sys,json
from fractions import Fraction as F
d=json.load(open(sys.argv[1]));T=[F(t) for t in d['T']];Q=[F(q) for q in d['Q']];n=d['n'];A,Ap,mu=F(d['A']),F(d['Ap']),F(d['mu'])
K=len(T)-1;L=len(Q);N=sum(map(sum,n))
assert len(n)==K+1 and all(len(r)==L and min(r)>=0 for r in n) and 0<T[0]<T[-1]==1 and T==sorted(set(T)) and Q==sorted(set(Q)) and Q[0]>=1 and A>=0 and 0<=Ap<=1 and mu>=0
D=[F(sum(n[i]),1)/(T[i+1]-T[i]) for i in range(K)];assert D==sorted(D)
mid=[(T[i]+T[i+1])/2 for i in range(K)]+[F(1)];bad=0
for g in range(L):                      # g thresholds given up; c in [Q[g-1],Q[g]] (Q[-1]:=0)
    kept=[F(sum(r[g:]),N) for r in n]
    for c in ((F(0) if g==0 else Q[g-1]),Q[g]):
        base=sum(k*m for k,m in zip(kept,mid))+(1-sum(kept))*c
        for x in (F(0),c):
            U=F(0);cons=[(T[0],U)]
            for i in range(K): U+=kept[i];cons.append((T[i+1],U))
            cons.append((F(1),U+kept[K]))
            bad+=sum(base+x*u<A*y+Ap*x-mu for y,u in cons)
c=Q[-1];bad+=(c<A+Ap*c-mu)
R=(3+2*mu)/(A+Ap);print('violations',bad,'ratio',R,float(R),'< 191038/100000:',R<F(191038,100000),'< 29258/15279:',R<F(29258,15279))
