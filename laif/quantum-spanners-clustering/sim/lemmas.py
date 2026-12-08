"""Clustering algorithm of [2] (README) with phase-start semantics and an explicit set of alive edges. At the start of
every phase it asserts that the alive test of Lemma 1 agrees with the alive set, and for every vertex that the doubling
rule of Lemma 2, run on exact smallest values of different type, returns exactly the clusters lighter than w_0 and
stops at d <= 2(a_v + 1). It then asserts stretch <= 2k - 1. Random graphs, n from 5 to 40, k = 2, 3, 4, unit, tied and
random weights. usage: lemmas.py [seed]"""
import sys, math, random, heapq
def gnp(n,p,rng,unit):
    adj=[dict() for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            if rng.random()<p:
                w=1.0 if unit else rng.choice([1,2,3]) if rng.random()<.5 else rng.random()
                adj[i][j]=w; adj[j][i]=w
    return adj
def run(adj,k,rng):
    n=len(adj); W=lambda v,x:(adj[v][x],min(v,x),max(v,x))
    alive={frozenset((v,x)) for v in range(n) for x in adj[v]}
    cl=[[v for v in range(n)]]  # cl[j][v]
    D=[None]  # D[j][v]
    H=set(); p=n**(-1/k); stops=0
    def lemma1(v,x,i):
        if cl[i-1][v] is None or cl[i-1][x] is None: return False
        for j in range(1,i):
            if cl[j][v]==cl[j][x]: return False
            if cl[j-1][x] in D[j][v] or cl[j-1][v] in D[j][x]: return False
        return True
    for i in range(1,k+1):
        # Lemma 1 check at start of phase i
        for v in range(n):
            for x in adj[v]:
                assert (frozenset((v,x)) in alive)==lemma1(v,x,i),(i,v,x)
        prev=cl[i-1]
        if i==k:
            for v in range(n):
                best={}
                for x in adj[v]:
                    if frozenset((v,x)) not in alive: continue
                    c=prev[x]; e=(W(v,x),x)
                    if c not in best or e<best[c]: best[c]=e
                for c,(w,x) in best.items(): H.add(frozenset((v,x)))
            break
        ids={c for c in prev if c is not None}
        samp={c for c in ids if rng.random()<p}
        new=[c if c in samp else None for c in prev]
        Di=[set() for _ in range(n)]; dele=set()
        for v in range(n):
            if prev[v] is None or prev[v] in samp: continue
            best={}; items=[]
            for x in adj[v]:
                c=prev[x]; ed=frozenset((v,x))
                val=W(v,x) if ed in alive else (math.inf,)
                items.append((val,c,x))
                if ed not in alive: continue
                if c not in best or (W(v,x),x)<best[c]: best[c]=(W(v,x),x)
            sb=[(e,c) for c,e in best.items() if c in samp]
            if not sb:
                for c,(w,x) in best.items(): H.add(frozenset((v,x)))
                Di[v]=set(best); w0=(math.inf,); a=len(best)
                for x in adj[v]: dele.add(frozenset((v,x)))
            else:
                (w0,x0),c0=min(sb); H.add(frozenset((v,x0))); new[v]=c0
                lt=[c for c,e in best.items() if e[0]<w0 and c!=c0]
                for c in lt: H.add(frozenset((v,best[c][1])))
                Di[v]=set(lt)|{c0}; a=len(lt)+1
                for x in adj[v]:
                    if prev[x] in Di[v]: dele.add(frozenset((v,x)))
            # Lemma 2 stopping rule with exact Problem-3 oracle: type minima sorted
            tm={}
            for val,c,x in items:
                if c not in tm or val<tm[c]: tm[c]=val
            srt=sorted(tm.values()); d=1
            while True:
                out=srt[:d]; below=[u for u in out if u<w0 and u!=(math.inf,)]
                if len(below)<d: break
                d*=2
            target=sorted(u for c,u in tm.items() if u<w0 and c not in samp)
            assert below==target,(below,target)
            assert d<=2*(a+1)
        alive-=dele
        cl.append(new); D.append(Di)
        for ed in list(alive):
            v,x=tuple(ed)
            if new[v] is not None and new[v]==new[x]: alive.discard(ed)
    return H
def stretch(adj,H,k):
    n=len(adj); h=[dict() for _ in range(n)]
    for e in H:
        a,b=tuple(e); h[a][b]=adj[a][b]; h[b][a]=adj[a][b]
    for s in range(n):
        dist={s:0}; pq=[(0,s)]
        while pq:
            d0,u=heapq.heappop(pq)
            if d0>dist[u]: continue
            for x,w in h[u].items():
                if d0+w<dist.get(x,math.inf): dist[x]=d0+w; heapq.heappush(pq,(d0+w,x))
        for x,w in adj[s].items(): assert dist.get(x,math.inf)<=(2*k-1)*w+1e-9,(s,x)
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); cnt=0
for t in range(300):
    n=rng.randint(5,40); adj=gnp(n,rng.choice([.1,.3,.6,.9]),rng,rng.random()<.4)
    for k in (2,3,4):
        H=run(adj,k,rng); stretch(adj,H,k); cnt+=1
print("ok",cnt)
