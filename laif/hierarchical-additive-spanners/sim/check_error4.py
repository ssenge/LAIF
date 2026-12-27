# Section 4: gadgets and parallel lines, error below 6
import random, time
from collections import deque
random.seed(1); T0=time.time()
class G:
    """level 0: gadget paths; level (t): stars; level (t,i,j): one line + its two attachments."""
    def __init__(s,h,g,T,F):
        s.h,s.g,s.T,s.F=h,g,T,F; s.id={}; s.adj=[]; s.E=set(); s.par=[]
        s.N=g*g+h*T
        for k in range(h+1):
            for a in range(s.N): s.v('L',k,a)
        for side in 'ST':
            for i in range(g):
                for x in range(F): s.v(side+'F',i,x)
                for t in range(1,T+1): s.v(side+'C',i,t)
                for p in range(2,4*T): s.v(side+'P',i,p)
                for p in range(2,4*T-1): s.add(s.v(side+'P',i,p),s.v(side+'P',i,p+1))
        s.n=len(s.adj)
    def v(s,*k):
        if k not in s.id: s.id[k]=len(s.adj); s.adj.append([])
        return s.id[k]
    def add(s,a,b):
        e=(min(a,b),max(a,b)); assert e not in s.E   # levels are edge-disjoint
        s.E.add(e); s.adj[a].append(b); s.adj[b].append(a)
    def stars(s,t):
        for side in 'ST':
            for i in range(s.g):
                c=s.v(side+'C',i,t); s.add(c,s.v(side+'P',i,2*t))
                for x in range(s.F): s.add(c,s.v(side+'F',i,x))
    def line(s,t,i,j):
        a=s.g*(s.g-1-i)+j
        P=[s.v('L',k,a+k*t) for k in range(s.h+1)]
        s.add(s.v('SP',i,4*s.T+1-2*t),P[0]); s.add(s.v('TP',j,4*s.T+1-2*t),P[-1])
        for u,w in zip(P,P[1:]): s.add(u,w)
        return P
    def dist(s,a,b,ban=()):
        ban=set(ban)|{(y,x) for x,y in ban}; d={a:0}; q=deque([a])
        while q:
            u=q.popleft()
            if u==b: return d[u]
            for w in s.adj[u]:
                if w not in d and (u,w) not in ban: d[w]=d[u]+1; q.append(w)
        return 10**9
def run(h,g,T,F,prob,order=1,strict=True):
    G_=G(h,g,T,F); n0=2*g*(F+5*T-2)+(h+1)*(g*g+h*T); assert G_.n==n0
    tests=bad=0; tight=False
    for t in range(1,T+1):
        G_.stars(t)
        for i in range(g)[::order]:
            for j in range(g)[::order]:
                P=G_.line(t,i,j)
                if random.random()>prob: continue
                x=G_.v('SF',i,random.randrange(F)); y=G_.v('TF',j,random.randrange(F))
                fx=(x,G_.v('SC',i,t)); fy=(y,G_.v('TC',j,t)); base=2*(3+4*T+1-4*t)+h
                assert G_.dist(x,y)==base
                for e in zip(P,P[1:]):
                    d=G_.dist(x,y,[fx,fy,e]); tests+=1
                    if d<base+6: bad+=1
                    tight|= d==base+6
                    if strict:
                        assert d>=base+6
                        assert G_.dist(x,y,[e])>=base+2 and G_.dist(x,y,[fx,e])>=base+4 and G_.dist(x,y,[fx,fy])>=base+4
    assert len(G_.E)==2*g*(4*T-3)+2*g*T*(F+1)+T*g*g*(h+2)
    print(f"h={h} g={g} T={T} F={F} n={n0} m={len(G_.E)} order={order} tests={tests} below+6={bad} tight={tight} {time.time()-T0:.1f}s")
    return bad
run(2,4,8,8,1)           # q=2 of the n^{8/5} choice, all levels
run(1,1,1,1,1); run(1,3,4,2,1); run(3,3,9,3,1); run(4,2,8,2,1)   # edge cases
run(2,8,16,16,.05)       # h=q, g=q^3, T=F=q^4 at q=2
run(3,9,27,27,.03)       # q=3
assert run(2,4,8,8,1,order=-1,strict=False)>0   # control: reversed order inside a phase breaks uniqueness
for q in range(1,200):
    n=2*q*q*(q**3+5*q**3-2)+(q+1)*2*q**4; assert n==14*q**5+2*q**4-4*q*q<=16*q**5
print("ok")
