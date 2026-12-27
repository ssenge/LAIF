from collections import deque
def adj(E,l,drop=frozenset()):
    A={}
    for (u,v),le in E.items():
        A.setdefault(u,[]);A.setdefault(v,[])
        if le<=l and (u,v) not in drop: A[u].append(v);A[v].append(u)
    return A
def bfs(A,s):
    D={s:0};C={s:1};q=deque([s])
    while q:
        u=q.popleft()
        for w in A[u]:
            if w not in D: D[w]=D[u]+1;C[w]=0;q.append(w)
            if D[w]==D[u]+1: C[w]+=C[u]
    return D,C
