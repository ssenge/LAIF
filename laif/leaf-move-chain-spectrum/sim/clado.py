"""Transition matrix from the definition of the chain only.
Trees with n leaves (inner degree 3), leaves coloured with colour multiset mu: orbit chain under the Young subgroup S_mu.
One step: uniform leaf out, suppress, same leaf in at one of the 2n-5 edges. M = n(2n-5) P has integer entries.
mu = 1^n is the full labelled chain."""
import sys
from collections import Counter
from functools import lru_cache
import numpy as np
sys.setrecursionlimit(10000)
NC=32                      # ids 0..NC-1 are leaves of that colour
kids=[None]*NC; size=[1]*NC; idx={}
def pair(a,b):
    if a>b: a,b=b,a
    k=(a,b)
    if k not in idx:
        idx[k]=len(kids); kids.append(k); size.append(size[a]+size[b])
    return idx[k]
def canon(br):             # br: 2 or 3 branches; result: branches at the centroid, sorted
    n=sum(size[b] for b in br)
    while True:
        br=sorted(br,key=lambda t:size[t]); big=br.pop()
        s=size[big]
        if 2*s==n: return tuple(sorted((big, br[0] if len(br)==1 else pair(*br))))
        if 2*s<n: return tuple(sorted(br+[big]))
        br=[*kids[big], br[0] if len(br)==1 else pair(*br)]
@lru_cache(None)
def ins(t,x):              # all trees after putting x on an edge of t (edge above t included)
    r=[pair(t,x)]
    if kids[t]:
        a,b=kids[t]; r+=[pair(u,b) for u in ins(a,x)]+[pair(a,u) for u in ins(b,x)]
    return r
@lru_cache(None)
def dele(t,x):             # all trees after removing one leaf of colour x from t (None: t disappears)
    if not kids[t]: return [None] if t==x else []
    a,b=kids[t]
    return [b if u is None else pair(u,b) for u in dele(a,x)]+[a if u is None else pair(a,u) for u in dele(b,x)]
def Ins(T,x):
    r=[]
    for i,t in enumerate(T):
        o=list(T[:i]+T[i+1:])
        L=ins(t,x)
        if len(T)==2 and i==1: L=L[1:]     # the middle edge only once
        r+=[canon(o+[u]) for u in L]
    return r
def Del(T,x):
    r=[]
    for i,t in enumerate(T):
        o=list(T[:i]+T[i+1:])
        r+=[canon(o if u is None else o+[u]) for u in dele(t,x)]
    return r
@lru_cache(None)
def states(mu):            # mu: tuple of colour counts
    n=sum(mu)
    if n==3:
        L=[c for c,m in enumerate(mu) for _ in range(m)]
        return {canon(L):0}
    s=set()
    for c,m in enumerate(mu):
        if m:
            low=mu[:c]+(m-1,)+mu[c+1:]
            for T in states(low):
                s.update(Ins(T,c))
            break          # any one colour suffices
    return {T:i for i,T in enumerate(sorted(s))}
def steps(mu):             # sparse (row, col, count) of M = n(2n-5)P, row = from
    n=sum(mu); S=states(mu); E=Counter()
    for c,m in enumerate(mu):
        if not m: continue
        cache={}
        for T,i in S.items():
            for T1 in Del(T,c):
                if T1 not in cache: cache[T1]=[S[V] for V in Ins(T1,c)]; assert len(cache[T1])==2*n-5
                for j in cache[T1]: E[i,j]+=1
    return len(S),E
def dense(mu,dtype=np.int64):
    N,E=steps(mu); M=np.zeros((N,N),dtype)
    for (i,j),v in E.items(): M[i,j]=v
    return M
def rank_mod(M,p):
    from flint import nmod_mat
    return nmod_mat(M.shape[0],M.shape[1],[int(v)%p for v in M.ravel()],p).rank()
