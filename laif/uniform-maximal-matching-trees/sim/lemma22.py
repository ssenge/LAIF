"""Brute force of Lemma 2.2 (supports) for maximal matchings. K is a tree, ports carry data
m (matched by an external edge), f (external edges free, no requirement), r (p must be matched inside K).
Claim: if ports of distinct groups are >= 3 apart in K, partial data that are feasible group by group are jointly feasible."""
import itertools, random
from collections import deque
def rtree(m): return [(i,random.randrange(i)) for i in range(1,m)]
def dists(m,E):
    adj=[[] for _ in range(m)]
    for a,b in E: adj[a].append(b); adj[b].append(a)
    D=[]
    for s in range(m):
        d=[-1]*m; d[s]=0; q=deque([s])
        while q:
            u=q.popleft()
            for w in adj[u]:
                if d[w]<0: d[w]=d[u]+1; q.append(w)
        D.append(d)
    return D
def feasible_vectors(m,E,ports):
    out=set()
    for mask in range(1<<len(E)):
        S=[E[i] for i in range(len(E)) if mask>>i&1]; deg=[0]*m
        for a,b in S: deg[a]+=1; deg[b]+=1
        if max(deg,default=0)>1: continue
        unc=[(a,b) for i,(a,b) in enumerate(E) if not mask>>i&1 and not deg[a] and not deg[b]]
        if any(a not in ports and b not in ports for a,b in unc): continue
        opts=[(['m'] if not deg[p] else [])+['f']+(['r'] if deg[p] else []) for p in ports]
        for vec in itertools.product(*opts):
            val=dict(zip(ports,vec))
            if all(val.get(a)=='m' or val.get(b)=='m' for a,b in unc): out.add(vec)
    return out
def closure(sets,P):   # all partial patterns (None = unpinned) of feasible vectors
    return {tuple(v[i] if mask>>i&1 else None for i in range(P)) for v in sets for mask in range(1<<P)}
def feas(cl,ports,part): return tuple(part.get(p) for p in ports) in cl
def run(SEP,trials,seed):
    random.seed(seed); cases=fails=0; ex=None
    for _ in range(trials):
        m=random.randint(6,11); E=rtree(m); D=dists(m,E); k=random.randint(2,3); grp={}
        for v in random.sample(range(m),m):
            g=random.randrange(k)
            if len([u for u in grp if grp[u]==g])>=2: continue
            if all(D[v][u]>=SEP for u in grp if grp[u]!=g): grp[v]=g
        groups=sorted(set(grp.values()))
        if len(groups)<2: continue
        ports=sorted(grp); sets=closure(feasible_vectors(m,E,ports),len(ports))
        per={g:[p for p in ports if grp[p]==g] for g in groups}; feasG={}
        for g in groups:
            feasG[g]=[]
            for vals in itertools.product([None,'m','f','r'],repeat=len(per[g])):
                part={p:v for p,v in zip(per[g],vals) if v is not None}
                if feas(sets,ports,part): feasG[g].append(part)
        for combo in itertools.product(*[feasG[g] for g in groups]):
            part={}
            for c in combo: part.update(c)
            cases+=1
            if not feas(sets,ports,part): fails+=1; ex=ex or (E,grp,part)
    return cases,fails,ex
c,f,_=run(3,300,1); print('SEP=3: %d combos, %d failures'%(c,f)); assert f==0 and c>10000
c,f,ex=run(2,300,2); print('SEP=2: %d combos, %d failures (the hypothesis is needed)'%(c,f), ex); assert f>0
