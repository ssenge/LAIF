"""Girth, diameter and connectedness of G(x, y) for small bipartite graphs H of girth 2k+2.
k = 2: projective planes of order 2 and 3; k = 3: generalized quadrangle of order 2. Standard library only."""
import itertools, random
from collections import deque

def plane(q):
    pts=[p for p in itertools.product(range(q),repeat=3) if any(p) and next(c for c in p if c)==1]
    return [(i,len(pts)+j) for i,p in enumerate(pts) for j,l in enumerate(pts) if sum(a*b for a,b in zip(p,l))%q==0], 2*len(pts)

def quadrangle():      # points: pairs in {0..5}; lines: perfect matchings of K6
    pts=list(itertools.combinations(range(6),2))
    lines=[c for c in itertools.combinations(pts,3) if len(set(sum(c,())))==6]
    return [(i,15+j) for i,p in enumerate(pts) for j,l in enumerate(lines) if p in l], 30

def build(H,N,k,t,x,y):
    adj=[[] for _ in range(2*N+1)]
    def edge(a,b): adj[a].append(b); adj[b].append(a)
    def path(a,b,length,cut=None):
        prev=a
        for i in range(length):
            nxt=b if i==length-1 else len(adj)
            if i<length-1: adj.append([])
            if i!=cut: edge(prev,nxt)
            prev=nxt
    for u in range(N): edge(2*u,2*u+1)
    for e,(u,v) in enumerate(H):
        path(2*u,2*v,t,None if x[e] else t//2); path(2*u+1,2*v+1,t,None if y[e] else t//2)
    for u in range(N): path(2*N,2*u,(k+1)*t)
    path(2*N,2*N,(2*k+2)*t)
    return adj

def bfs(adj,s):
    d={s:0}; par={s:-1}; Q=deque([s]); best=float("inf")
    while Q:
        a=Q.popleft()
        for b in adj[a]:
            if b not in d: d[b]=d[a]+1; par[b]=a; Q.append(b)
            elif par[a]!=b: best=min(best,d[a]+d[b]+1)
    return d,best

if __name__=="__main__":
    rng=random.Random(5); seen=set()
    for (H,N),k,ts in ((plane(2),2,(1,2,3,5)),(plane(3),2,(1,2,3)),(quadrangle(),3,(1,2,3))):
        m=len(H); adjH=[[] for _ in range(N)]
        for u,v in H: adjH[u].append(v); adjH[v].append(u)
        assert min(bfs(adjH,s)[1] for s in range(N))==2*k+2
        for t in ts:
            sizes=set()
            for p in ("random","full","empty","one"):
                x=[rng.random()<.5 for _ in H] if p=="random" else [p!="empty"]*m
                for common in (False,True):
                    y=[not b for b in x]
                    if common:
                        if not any(x): continue
                        y[rng.choice([i for i in range(m) if x[i]])]=True
                    if p=="one": y=[bool(b) for b in y]; x,y=y,x
                    adj=build(H,N,k,t,x,y); sizes.add(len(adj))
                    d,_=bfs(adj,2*N)
                    assert len(d)==len(adj) and max(d.values())<=(k+1)*t+t+1
                    girth=min(bfs(adj,s)[1] for s in range(2*N+1))      # every cycle contains one of these
                    assert (girth==2*t+2 if common and 2*t+2<(2*k+2)*t else common or girth==(2*k+2)*t),(k,t,p,common,girth)
                    seen.add((k,common))
            assert len(sizes)==1
    assert len(seen)==4
    print("ok")
