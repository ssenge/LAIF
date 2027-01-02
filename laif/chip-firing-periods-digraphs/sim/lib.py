import math
def det(M):
    M=[r[:] for r in M];n=len(M);s=1;p=1
    if n==0: return 1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]: M[k],M[i]=M[i],M[k];s=-s;break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//p
        p=M[k][k]
    return s*M[-1][-1]
def lap(out):
    n=len(out);L=[[0]*n for _ in range(n)]
    for u in range(n):
        for w in out[u]: L[u][u]+=1;L[u][w]-=1
    return L
def pi(out):
    """arborescence counts pi_v (directed to v): exact, from one root and a rational solve, checked"""
    from fractions import Fraction as Fr
    n=len(out);L=lap(out);v=n-1;N=det([r[:v] for r in L[:v]])
    if N==0: return [det([[L[i][j] for j in range(n) if j!=w] for i in range(n) if i!=w]) for w in range(n)]
    # solve f L = 0, f_v=N : sum_{u<v} f_u L[u][w] = -N L[v][w]
    A=[[Fr(L[u][w]) for u in range(v)]+[Fr(-N*L[v][w])] for w in range(v)]
    for c in range(v):
        q=next(i for i in range(c,v) if A[i][c]!=0);A[c],A[q]=A[q],A[c]
        iv=1/A[c][c];A[c]=[x*iv for x in A[c]]
        for i in range(v):
            if i!=c and A[i][c]!=0:
                m=A[i][c];A[i]=[x-m*y for x,y in zip(A[i],A[c])]
    f=[A[i][v] for i in range(v)]+[Fr(N)]
    assert all(x.denominator==1 for x in f); f=[int(x) for x in f]
    for w in range(n): assert f[w]*len(out[w])==sum(f[u] for u in range(n) if w in out[u])
    return f
def rot(q,k,b=0):
    """rotational tournament i->i+1..i+(q-1)/2 on Z_q plus chain of k vertices, first one attached at b"""
    d=(q-1)//2;out=[{(i+j)%q for j in range(1,d+1)} for i in range(q)];a=b
    for _ in range(k):
        x=len(out);out.append(set(range(x))-{a});out[a].add(x);a=x
    return out
