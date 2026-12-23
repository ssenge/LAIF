"""Families of boundary distance functions: test unimodality, set encoding, and packing size against (K/s)^2."""
import random, sys
from collections import deque
def grid(w,h,p,rng):
    V={(x,y) for x in range(w) for y in range(h)}
    inner=[(x,y) for x in range(1,w-1) for y in range(1,h-1)]
    adj={v:[] for v in V}
    def bd(v): return v[0] in(0,w-1) or v[1] in(0,h-1)
    for x,y in V:
        for q in((x+1,y),(x,y+1)):
            if q in V and ((bd((x,y)) and bd(q)) or rng.random()<p): adj[x,y].append(q);adj[q].append((x,y))
        if x+1<w and y+1<h and rng.random()<p/2:
            a,b=((x,y),(x+1,y+1)) if rng.random()<.5 else ((x+1,y),(x,y+1)); adj[a].append(b);adj[b].append(a)
    cyc=[(x,0) for x in range(w-1)]+[(w-1,y) for y in range(h-1)]+[(x,h-1) for x in range(w-1,0,-1)]+[(0,y) for y in range(h-1,0,-1)]
    return adj,cyc
def bfs(adj,s):
    d={s:0};q=deque([s])
    while q:
        u=q.popleft()
        for v in adj[u]:
            if v not in d: d[v]=d[u]+1;q.append(v)
    return d
def up(f):
    K=len(f);U=set()
    for i in range(K):
        d=f[(i+1)%K]-f[i]; assert abs(d)<=1
        if d==1:U|={2*i,2*i+1}
        if d==0:U.add(2*i)
    return U
if __name__ == '__main__':
  rng=random.Random(5)
  for n in (12,18,26,36):
    for p in (.55,.8,1):
      adj,cyc=grid(n,n,p,rng);K=len(cyc);ds=[bfs(adj,c) for c in cyc]
      fam=list({tuple(d[v]-ds[0][v] for d in ds):1 for v in adj if v in ds[0]})
      S=[up(f) for f in fam]; assert all(len(s)==K for s in S)
      for _ in range(3000):
          a,b=rng.randrange(len(fam)),rng.randrange(len(fam))
          w=[x-y for x,y in zip(fam[a],fam[b])]; assert len(S[a]-S[b])==max(w)-min(w)
          sg=[1 if i in S[a] else -1 for i in range(2*K) if (i in S[a])!=(i in S[b])]
          assert sum(sg[i]!=sg[i-1] for i in range(len(sg)))<=2
      out=[]
      for s in (2,4,8):
          P=[]
          for A in sorted(S,key=lambda _:rng.random()):
              if all(len(A-B)>s for B in P):P.append(A)
          out.append((s,len(P),round(len(P)*s*s/K/K,3)))
      print(n,p,'K',K,'patterns',len(fam),'(s, greedy packing, times (s/K)^2):',out,flush=True)
