# Section 5: clustering, cross edges, Lemma 3, hitting sets, preserver; small artificial Delta and X_i. Argument: seed
import random, sys
from collections import deque, Counter
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1; random.seed(seed); INF=10**9
key=lambda a,b:(a,b) if a<b else (b,a)
def adj(n,E,l):
    A=[[] for _ in range(n)]
    for (u,v),x in E.items():
        if x<=l: A[u].append(v);A[v].append(u)
    return A
def bfs(A,src):
    D=[INF]*len(A);q=deque(src)
    for s in src:D[s]=0
    while q:
        u=q.popleft()
        for w in A[u]:
            if D[w]==INF:D[w]=D[u]+1;q.append(w)
    return D
def spath(A,u,v):                       # random shortest path
    D=bfs(A,[v])
    if D[u]==INF:return None
    P=[u]
    while P[-1]!=v:P.append(random.choice([w for w in A[P[-1]] if D[w]==D[P[-1]]-1]))
    return P
def graph(kind,n):
    E={}
    if kind=='band':                    # local dense band, distances shrink with the level
        w=random.choice((3,4,5));p=random.choice((.4,.7,1))
        c=[(i,j) for i in range(n) for j in range(i+1,min(n,i+w+1)) if j==i+1 or random.random()<p]
        c.sort(key=lambda e:e[1]-e[0]+2*random.random())
    elif kind=='blob':                  # chain of cliques/bicliques, joined by random matchings
        s=random.choice((4,5,6));n=n//s*s
        c=[(i,j) for i in range(n) for j in range(i+1,n) if (i//s==j//s and random.random()<.6) or (j//s==i//s+1 and random.random()<.5)]
        random.shuffle(c); c.sort(key=lambda e:e[1]-e[0]+4*random.random())
    else:                               # random, plus late long shortcuts
        c=[(i,i+1) for i in range(n-1)]+[(i,i+2) for i in range(n-2) if random.random()<.8]+[(i,i+3) for i in range(n-3) if random.random()<.8]
        c=list(dict.fromkeys(c)); random.shuffle(c)
        x=[key(*random.sample(range(n),2)) for _ in range(n//3)]
        c+=sorted({e for e in x if e not in set(c)},key=lambda e:e[1]-e[0])
    b=random.choice((1,3,10,len(c)//4+1))
    for t,e in enumerate(c):E[e]=1+t//b
    return n,E
def cluster(n,E,D):
    order=sorted(E,key=lambda e:(E[e],random.random()))
    G={v:set() for v in range(n)};C=[];HC=set()
    for u,v in order:
        if u in G and v in G:
            G[u].add(v);G[v].add(u);HC.add((u,v))
            x=u if len(G[u])>=D else v if len(G[v])>=D else None
            if x is not None:
                V={x}|G[x];C.append((V,x,E[u,v]))     # level = max level of F_i (last inserted edge)
                F=[key(a,b) for a in V for b in G[a]];assert max(E[f] for f in F)<=E[u,v]
                for a in V:
                    for b in G.pop(a):
                        if b in G:G[b].discard(a)
    seen=set()
    for V,_,_ in C:
        assert len(V)>=D+1 and not V&seen;seen|=V
    cross=set()
    for V,_,_ in C:
        done=set()
        for e in order:
            for a,b in (e,e[::-1]):
                if b in V and a not in V and a not in done:done.add(a);cross.add(e)
    return C,HC,cross
def PB(n,E,L,C,HC,U,U2,X,st):
    H={e:E[e] for e in HC};pairs=sorted({key(u,v) if (v in U and u in U2) else (u,v) for u in U for v in U2 if u!=v});drops=Counter();added=0;last={}
    for l in range(1,L+1):
        A=adj(n,E,l);B=adj(n,H,l);act=[V for V,_,x in C if x<=l]
        for V,c,x in C:
            if x<=l: assert all(w==c or H.get(key(w,c),INF)<=l for w in V)
        DG={u:bfs(A,[u]) for u in {p[0] for p in pairs}}
        DH={}
        for u,v in pairs:
            d=DG[u][v]
            if d>X:continue
            if u not in DH:DH[u]=bfs(B,[u])
            if DH[u][v]<=d+2:continue
            P=spath(A,u,v);miss={key(a,b) for a,b in zip(P,P[1:])}-set(H);meet=[V for V in act if V&set(P)]
            assert miss and all(any(set(e)&V for V in act) for e in miss)
            assert all(len(V&set(P))<=3 for V in meet) and len(miss)<=6*len(meet)
            o=[bfs(B,[u]),bfs(B,[v])]
            for e in miss:H[e]=E[e];B[e[0]].append(e[1]);B[e[1]].append(e[0])
            DH={};nw=[bfs(B,[u]),bfs(B,[v])]
            for V in meet:
                i0=min(V);ok=0
                for s,a,b in ((u,o[0],nw[0]),(v,o[1],nw[1])):
                    x,y=min(a[w] for w in V),min(b[w] for w in V)
                    if y<x and y<=X:
                        assert y<last.get((s,i0),INF);last[s,i0]=y   # monotone over all levels
                        drops[s,i0]+=1;ok=1
                assert ok
            added+=len(miss);st['paths']+=1;st['late']+=l>1
        B=adj(n,H,l)
        for u in {p[0] for p in pairs}:
            h=bfs(B,[u])
            for a,v in pairs:
                if a==u and DG[u][v]<=X:assert h[v]<=DG[u][v]+2
    assert all(x<=X+1 for x in drops.values())
    assert added<=6*(len(U)+len(U2))*len(C)*(X+1)
    st['maxdrop']=max(st['maxdrop'],max(drops.values(),default=0));st['bought']+=added
    return H
def run(kind,st,skip=None):
    k=random.choice((2,2,3,3,4));D=random.choice((2,3,4));x1=random.choice((4,5,6));X=[0]+[x1*2**i for i in range(k-1)]
    n,E=graph(kind,random.randint(40,75));L=max(E.values())
    C,HC,cross=cluster(n,E,D);S=sorted(c for _,c,_ in C)
    if len(S)<2:return
    sig={}
    for l in range(1,L+1):
        A=adj(n,E,l)
        for a in S:
            for b in S:
                if a<b:
                    P=spath(A,a,b)
                    if P:sig[a,b,l]=P
    pos=lambda x:[t for t in range(x) if 4*t>=x and 2*t<x]
    R=[S]
    for i in range(1,k):
        Z=[{Q[t] for t in pos(X[i])} for P in sig.values() if len(P)-1>X[i] for Q in (P,P[::-1])]
        r=[]
        while Z:
            j=Counter(w for z in Z for w in z);m=max(j.values());w=random.choice([a for a in j if j[a]==m]);r.append(w);Z=[z for z in Z if w not in z]
        R.append(r)
    H={e:E[e] for e in HC|cross}
    for i in range(1,k):
        if skip!=i:H.update(PB(n,E,L,C,HC,set(R[i-1]),set(R[i-1])|set(R[i]),X[i],st))
    T=R[k-1];best={}
    if skip!='pres':
      for l in range(1,L+1):               # Algorithm 1, alpha=1, beta=0
        A=adj(n,E,l)
        for a in T:
            for b in T:
                if a<b:
                    P=spath(A,a,b)
                    if P and len(P)-1<best.get((a,b),INF):
                        best[a,b]=len(P)-1
                        for e in zip(P,P[1:]):H[key(*e)]=E[key(*e)]
    for l in range(1,L+1):
        A=adj(n,E,l);B=adj(n,H,l);dh=[bfs(B,[v]) for v in range(n)]
        for v in range(n):
            g=bfs(A,[v])
            for w in range(n):
                if g[w]<INF:
                    e=dh[v][w]-g[w];st['maxerr']=max(st['maxerr'],e-4*k)
                    st['e%d'%k]=max(st['e%d'%k],e)
                    if skip is None:assert e<=4*k,(k,e)
        if skip is None:
            for (a,b,m),P in sig.items():
                if m!=l:continue
                lam=len(P)-1;i=next((i for i in range(1,k) if lam<=X[i]),k)
                st['istar%d/%d'%(i,k)]+=1
                p=[0];q=[lam]
                for t in range(1,i):
                    s=set(R[t]);p.append(next(z for z in pos(X[t]) if P[z] in s));q.append(lam-next(z for z in pos(X[t]) if P[lam-z] in s))
                c=p+q[::-1];assert all(x<y for x,y in zip(c,c[1:]))
                tot=0
                for t,(x,y) in enumerate(zip(c,c[1:])):
                    e=dh[P[x]][P[y]]-(y-x);tot+=e
                    assert e<=(0 if i==k and t==i-1 else 2)
                assert dh[a][b]-lam<=tot<=4*(k-1)
    st['runs']+=1;st['missing']+=len(E)-len(H)
if __name__=='__main__':
    import time;t0=time.time()
    for sk in (None,1,'pres'):
        st=Counter();st['maxerr']=-99;t1=time.time()
        while time.time()-t1<(16 if sk is None else 4):run(random.choice(('band','blob','short')),st,sk)
        print('skip',sk,dict(st))
