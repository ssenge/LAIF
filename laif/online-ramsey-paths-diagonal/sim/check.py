# Exact checks of Lemma B (weights), Theorem inequality ingredients, Builder construction, and exhaustive play vs Strategy 1 (n=4,5; d=1)
import networkx as nx, itertools as it, random, sys, time
from fractions import Fraction as Fr
from networkx.generators.atlas import graph_atlas_g
def S(G,d):
    A=set(G)
    for _ in range(d): A={v for v in A if sum(u in A for u in G[v])>=2}
    return A
def weights(G,d):
    A=S(G,d); w={v:Fr(0) if v in A else Fr(1) for v in G}
    for C in nx.connected_components(G):
        H=G.subgraph(C)
        if H.number_of_edges()>=len(C): continue
        if C&A:
            roots=[v for v in C-A if any(u in A for u in G[v])]; assert len(roots)>=2
            for r in roots[:2]: w[r]=Fr(1,2)
        else:
            D=nx.diameter(H)+1; assert D<=2*d; c=nx.center(H)
            if D==2*d: assert len(c)==2; w[c[0]]=w[c[1]]=Fr(1,2)
            else: w[c[0]]=Fr(0)
    return A,w
def test(G,d):
    A,w=weights(G,d); assert sum(w.values())<=G.number_of_edges()-len(A)
    for x,y in nx.non_edges(G):
        if w[x]+w[y]<1:
            G.add_edge(x,y); j=len(S(G,d))-len(A); G.remove_edge(x,y); assert j<=1,(G.edges,d,x,y,j)
t0=time.time(); cnt=0
for G in graph_atlas_g():
    if len(G):
        for d in (1,2,3): test(nx.Graph(G),d); cnt+=1
random.seed(1)
while time.time()-t0<30:
    n=random.randint(8,22); G=nx.Graph(); G.add_nodes_from(range(n)); lab=list(range(n)); random.shuffle(lab)
    p=random.random()*.35; back=random.randint(1,4)
    for i in range(1,n):
        if random.random()>p: G.add_edge(lab[i],lab[max(0,i-random.randint(1,back))])
    for _ in range(random.choice([0,0,0,1,2])): a,b=random.sample(range(n),2); G.add_edge(a,b)
    test(G,random.randint(1,4)); cnt+=1
print("Lemma B instances ok:",cnt)
# Builder construction
def red(R,e,n,d):
    R.add_edge(*e); ok=len(S(R,d))<=n-2*d-1
    if not ok: R.remove_edge(*e)
    return ok
k=0
for n in range(5,61):
    M=n//2
    for d in range(1,(M-1)//2+1):
        R=nx.Graph(); m=n-2*d-1; q=M//(2*d); r=M%(2*d); N=0
        E=[(('c',i),('c',(i+1)%m)) for i in range(m)]; U=[]
        for t in range(q):
            E+=[((t,i),(t,i+1)) for i in range(2*d-1)]; U+=[(t,i) for i in range(2*d)]
            if t==0 and d>1: E+=[((t,1),(t,2*d+i)) for i in range(r)]; U+=[(t,2*d+i) for i in range(r)]
        if d==1 and r: E+=[(('x',0),('x',1))]; U+=[('x',0)]
        for e in E: assert red(R,e,n,d); N+=1
        P=[]
        for i in range(n): P.append(U[i//2] if i%2 else ('c',i//2))
        assert len(set(P))==n
        for e in zip(P,P[1:]): assert not red(R,e,n,d); N+=1
        assert N==2*n-2-2*d+M-M//(2*d),(n,d,N); k+=1
print("Builder construction ok for",k,"(n,d) pairs")
def hasP(G,n):
    def ext(v,seen): return len(seen)==n or any(u not in seen and ext(u,seen|{u}) for u in G[v])
    return any(ext(v,{v}) for v in G)
def play(n,d,limit):
    lev=[nx.Graph()]
    for t in range(1,limit+1):
        new={}
        for G in lev:
            k=len(G); cand=[e for e in nx.non_edges(G)]+[(v,k) for v in G]+[(k,k+1)]
            R0=nx.Graph([(a,b) for a,b,c in G.edges(data='c') if c==1])
            for e in cand:
                R=R0.copy(); c=1 if red(R,e,n,d) else 2; H=G.copy(); H.add_edge(*e,c=c)
                col=nx.Graph([(a,b) for a,b,x in H.edges(data='c') if x==c])
                if hasP(col,n): return t
                h=nx.weisfeiler_lehman_graph_hash(H,edge_attr='c'); L=new.setdefault(h,[])
                if not any(nx.is_isomorphic(H,K,edge_match=lambda a,b:a['c']==b['c']) for K in L): L.append(H)
        lev=[g for L in new.values() for g in L]; print(' n',n,'round',t,'states',len(lev),flush=True)
    return None
for n in (4,5): print("exact rounds Builder needs vs Strategy 1, n=%d d=1:"%n, play(n,1,8))
