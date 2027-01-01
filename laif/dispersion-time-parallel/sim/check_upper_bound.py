"""Pathwise checks (random graphs) of the facts used in proofs/UPPER_BOUND.md; exact check of Lemma 2."""
import random, numpy as np
from collections import Counter
def graph(n,rng):
    while 1:
        a=[set() for _ in range(n)]
        for i in range(1,n):
            j=rng.randrange(max(0,i-3),i); a[i].add(j); a[j].add(i)
        for _ in range(rng.randrange(n)):
            i,j=rng.sample(range(n),2); a[i].add(j); a[j].add(i)
        return [sorted(s) for s in a]
class Walks:                                   # one fixed infinite walk per index
    def __init__(s,g,v,m,rng): s.g=g; s.w=[[v] for _ in range(m)]; s.r=rng
    def at(s,i,t):
        w=s.w[i]
        while len(w)<=t: w.append(s.r.choice(s.g[w[-1]]))
        return w[t]
def seq(W,m):
    occ={}; L=[]
    for i in range(m):
        t=0
        while W.at(i,t) in occ: t+=1
        occ[W.at(i,t)]=i; L.append(t)
    return occ,L
def labelled(W,m):                             # lower label displaces higher; walks attached to labels
    occ={W.at(0,0):0}; c=[0]*m; mov=set(range(1,m)); t=0
    while mov:
        t+=1
        arr={}
        for i in mov: c[i]+=1; arr.setdefault(W.at(i,c[i]),[]).append(i)
        for y,l in arr.items():
            z=l+([occ[y]] if y in occ else []); b=min(z); occ[y]=b
            mov.update(z); mov.discard(b)
    return occ,c,t
def token(W,ids):                              # ordinary parallel process, walks attached to tokens
    occ={}; L={}; t=0; mov=list(ids)
    while mov:
        new=[]
        for i in mov:
            y=W.at(i,t)
            if y in occ: new.append(i)
            else: occ[y]=i; L[i]=t
        mov=new; t+=1
    return set(occ),L
rng=random.Random(1); cnt=0
for _ in range(1500):
    n=rng.randrange(4,13); g=graph(n,rng); v=rng.randrange(n); W=Walks(g,v,n,rng)
    for m in range(2,n+1):
        o,L=seq(W,m); p,c,t=labelled(W,m); assert o==p and L==c      # Lemma 1
        S,T=token(W,range(m))
        for i in range(m):
            Si,_=token(W,[j for j in range(m) if j!=i]); assert Si<S # Lemma 4(b)
            assert all(W.at(i,s) in Si for s in range(T[i]))         # Lemma 4(a)
            cnt+=1
print("pathwise ok",cnt)
def surv(P,A,t):
    Q=P.copy(); Q[:,A]=0; h=np.ones(len(P)); h[A]=0
    for _ in range(t): h=Q@h
    return h                                   # P_x(T_A>t)
worst=0
for _ in range(25):
    n=rng.randrange(6,12); g=graph(n,rng); P=np.zeros((n,n))
    for i in range(n): P[i,g[i]]=1/len(g[i])
    for x in range(n):
        ls=sorted(max(seq(Walks(g,x,n,rng),n)[1]) for _ in range(300)); t=ls[200]  # P(tau<=t) about 2/3
        for _ in range(20):
            A=rng.sample(range(n),rng.randrange(1,n+1)); q=surv(P,A,t)[x]; m=n-len(A)
            assert n*q<2*m+4; worst=max(worst,n*q-m)
print("Lemma 2 ok; max of nq-m:",worst)
