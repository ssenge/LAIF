# Section 3: rows x columns of links, error below 4
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
k=4
for p,L,M in((1,3,2),(2,1,2),(2,2,2),(2,3,2),(3,2,1),(3,3,2)):
    E={}
    for r in range(p):
        for c in range(p):
            m=(2*L-1)*k
            for t in range(m): E[('x',r,c,t),('x',r,c,t+1)]=1
            for l in range(1,L+1):
                E[('b',r,c,l),('x',r,c,(l-1)*k)]=l; E[('x',r,c,m-(l-1)*k),('c',r,c,l)]=l
                for i in range(M): E[('a',r,i),('b',r,c,l)]=1; E[('c',r,c,l),('d',c,i)]=1
    forced=0
    for l in range(1,L+1):
        G=adj(E,l)
        for r in range(p):
            for c in range(p):
                forced+=M
                for i in range(M):
                    g=bfs(G,('a',r,i))[0]
                    for j in range(M):
                        h=bfs(adj(E,l,{(('a',r,i),('b',r,c,l)),(('c',r,c,l),('d',c,j))}),('a',r,i))[0]
                        assert h[('d',c,j)]>=g[('d',c,j)]+4
    print('depth ok p,L,M',p,L,M,'n',len(adj(E,L)),'forced',forced)
