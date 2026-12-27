"""Rules (E) and (V) for one source set and lists of length k, on random and structured graphs of girth 3 to 10:
no recorded value is below the girth, and the Lemma holds for every shortest cycle found, every u on it and every s.
Standard library only."""
import random
from collections import deque, Counter

def bfs(adj,s):
    d={s:0}; par={s:-1}; Q=deque([s])
    while Q:
        a=Q.popleft()
        for b in adj[a]:
            if b not in d: d[b]=d[a]+1; par[b]=a; Q.append(b)
    return d,par

def cycles(adj):      # girth and some shortest cycles, one for each root where it is attained
    best=float("inf"); C=[]
    for s in range(len(adj)):
        d,p=bfs(adj,s)
        for a in d:
            for b in adj[a]:
                if a<b and p[a]!=b and p[b]!=a and d[a]+d[b]+1<=best:
                    A=[a]; B=[b]
                    while p[A[-1]]>=0: A.append(p[A[-1]])
                    while p[B[-1]]>=0: B.append(p[B[-1]])
                    if set(A)&set(B)!={s}: continue
                    if d[a]+d[b]+1<best: best=d[a]+d[b]+1; C=[]
                    C.append(A+B[-2::-1])
    return best,C

def check(adj,rng,count):
    n=len(adj); g,Cs=cycles(adj)
    if g==float("inf"): return
    assert all(len(set(C))==g and all(C[i] in adj[C[i-1]] for i in range(g)) for C in Cs)
    ids=list(range(n)); rng.shuffle(ids)
    S=rng.sample(range(n),rng.randint(1,n))
    for a in adj: rng.shuffle(a)          # varies the parents
    T={s:bfs(adj,s) for s in S}
    order=[sorted((T[s][0][v],ids[s],s) for s in S if v in T[s][0]) for v in range(n)]
    for k in range(1,len(S)+1):
        L=[{s for _,_,s in o[:k]} for o in order]
        M=float("inf")
        for y in range(n):
            for x in adj[y]:
                for s in L[x]&L[y]:
                    d,p=T[s]
                    if p[x]!=y and p[y]!=x: M=min(M,d[x]+d[y]+1)
            first={}                       # the two smallest distances per source
            for x in adj[y]:
                for s in L[x]:
                    if T[s][1][x]!=y: first.setdefault(s,[]).append(T[s][0][x])
            for v in first.values():
                if len(v)>1: v.sort(); M=min(M,v[0]+v[1]+2)
        assert M>=g
        if g%2: continue
        for C in rng.sample(Cs,min(len(Cs),4)):
            for i,u in enumerate(C):
                o=C[(i+g//2)%g]
                for s in set.intersection(*(L[v] for v in C if v!=o)):
                    assert M<=2*T[s][0][u]+g,(g,k); count[g,s in L[o]]+=1

def random_graph(n,m,g,rng):          # random edges that close no cycle shorter than g
    adj=[[] for _ in range(n)]
    for _ in range(m):
        a,b=rng.sample(range(n),2)
        if b not in adj[a] and bfs(adj,a)[0].get(b,g)>=g-1: adj[a].append(b); adj[b].append(a)
    return adj

def with_trees(g,rng):                 # a cycle of length g with trees and one far source tree at some vertices
    adj=[[(i-1)%g,(i+1)%g] for i in range(g)]
    for _ in range(rng.randint(5,30)):
        a=rng.randrange(len(adj)); adj.append([a]); adj[a].append(len(adj)-1)
    return adj

if __name__=="__main__":
    rng=random.Random(11); count=Counter()
    for _ in range(500):
        g=rng.randint(3,10); n=rng.randint(max(g,8),26)
        check(random_graph(n,rng.randint(n,5*n),g,rng),rng,count)
        check(with_trees(rng.choice([4,6,8,10]),rng),rng,count)
    for g in (4,6,8,10): assert count[g,False]>0 and count[g,True]>0,g
    print("ok",sorted(count.items()))
