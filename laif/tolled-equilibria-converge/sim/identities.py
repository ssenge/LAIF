"""Exact unit-grid check of Lemma 5 (trivial K) and Lemma 6 Step 1 / identity (7), with random data."""
from fractions import Fraction as F
import random
random.seed(3)
def run(trivial, sign):
    nV=4; N=90; v0=0
    pi=[random.randint(0,3) for _ in range(nV)]
    E=[]
    for i in range(1,nV):
        j=random.randrange(i); E.append((i,j) if random.random()<.5 else (j,i))
    tree=len(E)
    for _ in range(3): E.append(tuple(random.sample(range(nV),2)))
    if trivial:
        pi0=min(pi); E=[(v,w,pi[v]-pi[w]) if pi[v]>=pi[w] else (w,v,pi[w]-pi[v]) for v,w in E]
    else: E=[(v,w,random.randint(0,2)) for v,w in E]
    m=len(E); rnd=lambda: F(random.randint(0,12),6)
    x=[[rnd() for _ in range(N)] for _ in E]
    g=lambda z,e,f: z[e][f] if 0<=f<N else F(0)
    div=lambda z,v,f: sum(g(z,e,f) for e,(a,b,p) in enumerate(E) if a==v)-sum(g(z,e,f+p) for e,(a,b,p) in enumerate(E) if b==v)
    b=lambda z,f: sum(g(z,e,f+h) for e,(a,c,p) in enumerate(E) for h in range(p))
    mid=range(30,60)
    for f in mid: assert b(x,f+1)-b(x,f)==-sum(div(x,v,f) for v in range(nV))
    if trivial:
        for f in mid: assert b(x,f)==sum(div(x,v,f+h) for v in range(nV) for h in range(pi[v]))
        return 1
    # tree paths to v0, as (arc, direction)
    adj={v:[] for v in range(nV)}
    for e,(a,c,p) in enumerate(E):
        if e<tree: adj[a].append((e,1,c)); adj[c].append((e,-1,a))
    path={v0:[]}; st=[v0]
    while st:
        u=st.pop()
        for e,s,w in adj[u]:
            if w not in path: path[w]=[(e,-s)]+path[u]; st.append(w)
    def send(z,amt,walk):          # amt[f] leaves the start node at grid time f
        off=0
        for e,s in walk:
            p=E[e][2]
            if s<0: off-=p         # arrive at tail at time f-off = (old)+p, value sits at that index
            for f in range(N):
                i=f-off
                if 0<=i<N: z[e][i]+=s*amt[f]
            if s>0: off+=p
        return off
    W=None
    for e in range(tree,m):
        a,c,p=E[e]; rev=[(q,-s) for q,s in reversed(path[a])]
        w=rev+[(e,1)]+path[c]; P=sum(s*E[q][2] for q,s in w)
        if P: W=w if P>0 else [(q,-s) for q,s in reversed(w)]; P=abs(P); break
    if W is None: return 0
    th=[F(random.randint(2,6),12) for _ in range(N)]
    z=[[th[f]*x[e][f] for f in range(N)] for e in range(m)]
    gv={v:[div(z,v,f) for f in range(N)] for v in range(nV)}
    for v in range(1,nV): send(z,[-q for q in gv[v]],path[v])
    eta1=sign*F(3,8); core=range(25,65)
    for f in core: assert all(div(z,v,f)==0 for v in range(1,nV))
    H=[div(z,v0,f) for f in range(N)]; b1=[b(z,f) for f in range(N)]
    a=[(eta1-q)/P for q in b1]; assert send(z,a,W)==P
    for f in mid:
        assert all(div(z,v,f)==0 for v in range(1,nV))
        assert div(z,v0,f)==H[f]-sum(H[f:f+P])/P
        assert b(z,f)==b1[f]+sum(a[f:f+P])
    Th=[[rnd()-1 for _ in range(N)] for _ in range(nV)]; al,be=35,55
    S=lambda e,f: -Th[E[e][0]][f]+Th[E[e][1]][f-E[e][2]]
    Wf=lambda f: sum(z[e][q+p]*Th[c][q] for e,(_,c,p) in enumerate(E) for q in range(f-p,f))
    assert sum(z[e][f]*S(e,f) for e in range(m) for f in range(al,be))==-sum(Th[v][f]*div(z,v,f) for v in range(nV) for f in range(al,be))+Wf(al)-Wf(be)
    return 1
print('trivial',sum(run(True,1) for _ in range(60)),'nontrivial',sum(run(False,random.choice([1,-1])) for _ in range(60)))
