"""Exact upper bound for EVERY order-only rule, n=3, k samples per label (standard library).  Data: block instances
(labels top to bottom, integer masses over a common denominator, number of blocks above t) and weights y.  Weak duality:
ratio <= max over rules of sum_i y_i Pr_i(reward>t)/Pr_i(max>t) with sum y_i=1; the maximum is taken word by word and order by order."""
import json,sys
from fractions import Fraction as F
from itertools import combinations,permutations,product
from math import factorial,comb
C=json.load(open(sys.argv[1])); k,D=C['k'],C['den']; N=k+1; L=3*N
def canon(w):
    ren={}
    for a in w: ren.setdefault(a,len(ren))
    return tuple(ren[a] for a in w),{b:a for a,b in ren.items()}
def partial(word,blocks):          # weight (times (N!)) that a prefix of length s falls in the given blocks, integers over D^s
    f=factorial(N); d=[0]*(L+1); d[0]=F(1)
    for l,m in blocks:
        e=d[:]
        for s in range(L):
            if d[s]:
                p=d[s]; t=s
                while t<L and word[t]==l: t+=1; p=p*m/(t-s); e[t]+=p
        d=e
    return d
W=sorted(set(permutations([0]*N+[1]*N+[2]*N))) if k==1 else None
if W is None:
    W=[]
    def rec(w,c):
        if len(w)==L: W.append(tuple(w)); return
        for l in range(3):
            if c[l]<N: c[l]+=1; rec(w+[l],c); c[l]-=1
    rec([],[0]*3)
ytot=sum(i['y'] for i in C['instances']); coef={}   # coef[(sample word,order)] = {('lam',):..,(p1,):..,(p1,p2):..}
inst=[]
for I in C['instances']:
    lab,mass,cut=I['lab'],I['mass'],I['cut']; assert all(sum(m for l,m in zip(lab,mass) if l==a)==D for a in range(3)) and min(mass)>=0 and I['y']>=0
    q=[F(1)]*3
    for l,m in zip(lab[:cut],mass[:cut]): q[l]-=F(m,D)
    inst.append((lab,mass,cut,F(I['y'],ytot)/(1-q[0]*q[1]*q[2])))
fct=F(factorial(N)**3,D**L)
for u in W:
    G=[F(0)]*(L+1)                 # G[c] = sum_i weight_i * Pr_i(word u, exactly c letters above t)
    for lab,mass,cut,wt in inst:
        a=partial(u,list(zip(lab,mass))[:cut]); 
        if not any(a): continue
        b=partial(u[::-1],list(zip(lab,mass))[cut:][::-1])
        for c in range(L+1):
            if a[c] and b[L-c]: G[c]+=wt*a[c]*b[L-c]*fct
    T=[sum(G[c] for c in range(p+1,L+1)) for p in range(L)]       # weight that position p is above t
    if not T[0]: continue
    pos=[[i for i in range(L) if u[i]==l] for l in range(3)]; n=F(1,(N)**3)
    for on in product(*pos):
        S=[i for i in range(L) if i not in on]; w,back=canon([u[i] for i in S]); rk=[sum(s<o for s in S) for o in on]
        for o in permutations(range(3)):
            i,j,l=(back[a] for a in o); d=coef.setdefault((w,o),{}); p1=rk[i]; p2=rk[j]+(on[i]<on[j])
            for key,x in ((('lam',),T[on[l]]),((p1,),T[on[i]]-T[on[l]]),((p1,p2),T[on[j]]-T[on[l]])): d[key]=d.get(key,0)+x*n
best={}
for (w,o),d in coef.items():
    v=d[('lam',)]
    for p1 in range(3*k+1): v+=max(F(0),d.get((p1,),F(0)),sum(max(F(0),d.get((p1,p2),F(0))) for p2 in range(3*k+2)))
    best[w]=max(best.get(w,F(0)),v)
b=sum(best.values()); print(sys.argv[1],'k =',k,'instances',len(inst),'every order-only rule has ratio <=',float(b)); 
if 'claim' in C: assert b<=F(C['claim']); print('VERIFIED <=',C['claim'],'=',float(F(C['claim'])))
