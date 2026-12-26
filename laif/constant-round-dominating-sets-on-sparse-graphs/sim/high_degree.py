"""Theorem 4: the least g_v(v) over 0 <= g <= y with g(V) <= Q and g(N[u]) >= 1 - eta for u in N(v) is at least
1 - eta - tQ/deg(v), on random graphs in which two vertices have fewer than t common neighbours.
Needs numpy and scipy."""
import random, numpy as np
from scipy.optimize import linprog
random.seed(2);tested=tight=0
for it in range(1500):
    n=random.randint(8,30);t=random.randint(1,4);N=[set() for _ in range(n)]
    ok=lambda:all(len(N[a]&N[b])<t for a in range(n) for b in range(a))
    for u,w in [(0,i) for i in range(1,n)]+[tuple(random.sample(range(n),2)) for _ in range(2*n)]:
        if w in N[u] or (u==0 and random.random()<.1):continue
        N[u].add(w);N[w].add(u)
        if not ok():N[u].remove(w);N[w].remove(u)
    M=np.array([[1.0 if (a==b or b in N[a]) else 0 for b in range(n)] for a in range(n)])
    y=linprog(np.ones(n),A_ub=-M,b_ub=-np.ones(n),bounds=(0,1),method='highs').x
    for v in range(n):
        if not N[v]:continue
        eta=random.choice([0,.05,.2]);Q=random.choice([1,2,4,n]);c=np.zeros(n);c[v]=1
        A=np.vstack([-M[sorted(N[v])],np.ones(n)]);b=np.r_[-(1-eta)*np.ones(len(N[v])),Q]
        r=linprog(c,A_ub=A,b_ub=b,bounds=[(0,min(1,yy+1e-9)) for yy in y],method='highs')
        if r.status==0:
            lb=1-eta-t*Q/len(N[v]);assert r.fun>=lb-1e-6,(r.fun,lb);tested+=1;tight+=lb>0
print("ok",tested,"nontrivial",tight)
