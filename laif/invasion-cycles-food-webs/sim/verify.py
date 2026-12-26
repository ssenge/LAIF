"""Exact checks of all counterexamples in the README, and of the subtree lemma for all trees with 2..10 vertices."""
from fractions import Fraction as F
import networkx as nx
from exact import matrix,equilibrium,rates,is_cycle
t=F(1,10)
EX={
 'P6':([t]*6,{(0,1):1,(2,1):1,(2,3):1,(3,4):1,(5,4):1},None,None),
 'H' :([t]*6,{(0,1):3,(0,2):1,(3,0):1,(4,1):2,(1,5):2},[-3,4,2,-1,-1,3],[(0,2),(0,2,5),(0,1,5),(0,1,3),(1,4),(1,2,4)]),
 'S' :([t]*6,{(0,1):3,(0,2):1,(3,0):1,(4,1):2,(2,5):3},[-3,14,3,-1,-1,11],[(0,1,3),(1,4),(1,2,4),(0,1,2,4),(0,2,5),(0,2,3)]),
}
EX['P6']=([t,1,t,t,1,t],EX['P6'][1],[-1,4,-2,-1,6,-2],[(1,2,3,4),(1,2,4,5),(0,1,4,5),(0,1,3,4)])
def table(name,A,b,cyc):
    b=[F(v) for v in b]
    print(name)
    for I in cyc:
        x=equilibrium(A,b,I); r=rates(A,b,x); assert all(r[i]==0 and x[i]>0 for i in I)
        print('  ',I,'x =',' '.join(map(str,x)),'| r =',' '.join(map(str,r)))
for name,(d,e,b,c) in EX.items():
    A=matrix(d,e); assert all(A[i][j]==-A[j][i] for i in range(6) for j in range(6) if i!=j)
    G=nx.Graph(e.keys()); assert nx.is_tree(G) and len(G)==6
    X,Y=nx.bipartite.sets(G); assert len(X)==len(Y)==3
    table(name,A,b,c); assert is_cycle(A,b,c),name
# directed food cycles C_k, strength 2, unit self-limitation, b=1
for k in range(3,9):
    A=matrix([1]*k,{(i,(i+1)%k):2 for i in range(k)}); assert is_cycle(A,[1]*k,[(i,) for i in range(k)][::-1])
# subtree lemma: a tree contains P6, H or S iff both colour classes have at least 3 vertices
P=[nx.Graph(EX[k][1].keys()) for k in 'P6 H S'.split()]
def contains(T,Q): return nx.algorithms.isomorphism.GraphMatcher(T,Q).subgraph_is_monomorphic()
for n in range(2,11):
    m=0
    for T in nx.nonisomorphic_trees(n):
        X,Y=nx.bipartite.sets(T); m+=1; assert (min(len(X),len(Y))>=3)==any(contains(T,Q) for Q in P)
    print('trees with',n,'vertices:',m,'checked')
print('ALL OK')
