"""Diameter of the subdivided lattice network, all vertices, by BFS."""
import random
from collections import deque
def net(m,L,w,S,T):
    s=3*m;tri=[(a,b,s-a-b) for a in range(s+1) for b in range(s+1-a)];adj={};c=[0]
    def e(u,v): adj.setdefault(u,set()).add(v);adj.setdefault(v,set()).add(u)
    def path(u,v,l):
        for i in range(l-1): c[0]+=1;e(u,c[0]);u=c[0]
        e(u,v)
    for X in 'AB':
        for p in tri:
            for i,j in((0,1),(0,2),(1,2)):
                if p[i]>0:
                    q=list(p);q[i]-=1;q[j]+=1;path((X,p),(X,tuple(q)),w)
    for k in range(3): z=tuple(s if i==k else 0 for i in range(3));path(('A',z),('B',z),L*w)
    for p in tri:
        if max(p)<=2*m:
            for X,b,Q in(('A',p,S),('B',tuple(2*m-y for y in p),T)):
                a1,a2=('p',X,p,0),('p',X,p,1);path((X,b),a1,w);path(a1 if Q[p] else (X,b),a2,w)
    return adj,[p for p in tri if max(p)<=2*m]
def diam(adj):
    b=0
    for s in adj:
        d={s:0};q=deque([s])
        while q:
            u=q.popleft()
            for v in adj[u]:
                if v not in d:d[v]=d[u]+1;q.append(v)
        b=max(b,max(d.values()))
    return b
rng=random.Random(2);n=0
for m,L,w in((1,1,2),(1,1,3),(1,2,3),(1,3,4),(2,2,2),(2,3,2),(2,2,3),(2,4,2)):
    E=net(m,L,w,*[__import__('collections').defaultdict(bool)]*2)[1]
    for t in range(4):
        S={e:rng.random()<.5 for e in E};T={e:(not S[e]) and rng.random()<.7 for e in E}
        if t%2: x=rng.choice(E);S[x]=T[x]=True
        D=diam(net(m,L,w,S,T)[0]);th=(L+4*m+4)*w
        assert (D==th) if t%2 else D<=th-w,(m,L,w,t,D,th);n+=1
print('ok',n)
