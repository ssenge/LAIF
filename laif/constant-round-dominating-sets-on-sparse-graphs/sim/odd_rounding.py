"""Theorem 3 for odd d = 3, 5, 7: domination, the counting bounds and the size bound of the colouring step on 500
graphs. The density bound is checked by a maximum flow. Needs numpy, scipy and networkx."""
import random, itertools, numpy as np, networkx as nx
from scipy.optimize import milp, linprog, LinearConstraint, Bounds
def cl(G,v): return set(G[v])|{v}
def mds(G):
    A=nx.to_numpy_array(G,nodelist=range(len(G)))+np.eye(len(G))
    r=milp(np.ones(len(G)),constraints=LinearConstraint(A,1,np.inf),integrality=np.ones(len(G)),bounds=Bounds(0,1),options={'time_limit':3}); return round(r.fun)
def lpx(G,rng):
    n=len(G);A=nx.to_numpy_array(G,nodelist=range(n))+np.eye(n)
    c=np.array([1+rng.random()*rng.choice([0,0.01,0.5]) for _ in range(n)])
    return linprog(c,A_ub=-A,b_ub=-np.ones(n),bounds=(0,1)).x
def weak(K,rng):  # random colouring, repaired until weak
    col={v:rng.choice([0,0,1]) for v in K}
    for _ in range(10000):
        bad=[v for v in K if K.degree(v) and all(col[u]==col[v] for u in K[v])]
        if not bad: return col
        v=rng.choice(bad); col[v]^=1
    raise RuntimeError
def run(G,x,d,rng,N):
    a=d/2;t=1/(a+1);V=set(G)
    assert all(sum(x[u] for u in cl(G,v))>=1-1e-7 for v in V)
    W={v for v in V if x[v]>t+1e-9};R=V-set().union(set(),*[cl(G,v) for v in W])
    h={v:len(cl(G,v)&R) for v in V-W};H={v for v in h if h[v]>=d+1}
    U=R-set().union(set(),*[cl(G,v) for v in H]);D=W|H|U;Q=H&R;L=R-H-U
    Qs={q for q in Q if len(set(G[q])&R)==d and set(G[q])&R<=Q}
    J=G.subgraph(Qs);K=nx.Graph(J)
    for q in Qs:
        if J.degree(q)%2==0:K.add_edge(q,('leaf',q))
    assert all(K.degree(v)%2==1 and K.degree(v)<=d for v in K)
    col=weak(K,rng);GR=G.subgraph(R)
    Z={q for q in Qs if set(nx.single_source_shortest_path_length(GR,q,cutoff=2))<=Qs}
    Z1={z for z in Z if col[z]==1};D2=D-Z1
    assert all(cl(G,v)&D2 for v in V),'domination'
    w,l,z=len(W),len(L),len(H-R);P=sum((d+1-h[v])*x[v] for v in V-W-H);S=(w+l)/(a+1)+P
    assert (d+1)*sum(x)-len(D)>=S-1e-6
    assert len(Q-Qs)<=2*d*l and len(Qs-Z)<=4*d**3*l and len(Q-Z)<=5*d**3*l
    assert (d+1)*len(Z1)>=len(Z)-d*len(Qs-Z)
    assert N<=8*d**5*(len(Z1)+S)+1e-6
    assert len(D2)<=(d+1)*sum(x)-N/(8*d**5)+1e-6
    return len(Z1)
def gen(d,rng):
    G=nx.random_regular_graph(d,rng.choice(range(d+1,31 if d<6 else 40,2)) if False else 2*rng.randint((d+2)//2,14),seed=rng.randrange(10**9))
    G=nx.Graph(G)
    mode=rng.randrange(4)
    if mode==1:   # delete edges, add pendant leaves / hubs keeping density <= d/2
        for e in rng.sample(list(G.edges),rng.randint(1,4)): G.remove_edge(*e)
    if mode==2:   # several copies of K_{d,d} / K_{d+1} glued by a few paths
        B=rng.choice([nx.complete_graph(d+1),nx.complete_bipartite_graph(d,d)])
        G=nx.disjoint_union_all([B]*rng.randint(2,4))
        for _ in range(rng.randint(0,3)):
            u,v=rng.sample(list(G),2);m=len(G);nx.add_path(G,[u,m,m+1,v])
    if mode==3:   # leaves
        for v in rng.sample(list(G),min(len(G),rng.randint(1,5))): G.add_edge(v,len(G))
    return nx.convert_node_labels_to_integers(G)
def mad_ok(G,d):  # flow test: every subgraph has |E|<=d/2 |V|  (d integer)
    F=nx.DiGraph()
    for i,(u,v) in enumerate(G.edges):
        F.add_edge('s',('e',i),capacity=2);F.add_edge(('e',i),u,capacity=2);F.add_edge(('e',i),v,capacity=2)
    for v in G:F.add_edge(v,'t',capacity=d)
    return nx.maximum_flow_value(F,'s','t')==2*G.number_of_edges()
rng=random.Random(7);done=saved=0
while done<500:
    d=rng.choice([3,3,5,7]);G=gen(d,rng)
    if len(G)>60 or not mad_ok(G,d): continue
    N=mds(G)
    x=lpx(G,rng)
    if rng.random()<.5 and min(dict(G.degree).values())>=d: x=np.full(len(G),1/(d+1))
    saved+=run(G,x,d,rng,N)>0;done+=1
print('ok',done,'with saving',saved)
