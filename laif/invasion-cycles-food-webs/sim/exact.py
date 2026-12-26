"""Exact rational test of an invasion-graph cycle. A=-diag(d)+K, K skew (so A+A^T=-2diag(d)<0: Volterra-Lyapunov stable with H=Id)."""
from fractions import Fraction as F
def matrix(d,edges):              # edges: {(i,j): w>0} meaning i eats j with strength w
    n=len(d); A=[[F(0)]*n for _ in range(n)]
    for i in range(n): A[i][i]=-F(d[i]); assert F(d[i])>0
    for (i,j),w in edges.items(): assert F(w)>0; A[i][j]=F(w); A[j][i]=-F(w)
    return A
def equilibrium(A,b,I):
    I=list(I); m=len(I); M=[[A[i][j] for j in I]+[-b[i]] for i in I]
    for c in range(m):
        p=next(r for r in range(c,m) if M[r][c]!=0); M[c],M[p]=M[p],M[c]
        M[c]=[v/M[c][c] for v in M[c]]
        for r in range(m):
            if r!=c: M[r]=[a-M[r][c]*q for a,q in zip(M[r],M[c])]
    x=[F(0)]*len(b)
    for k,i in enumerate(I): x[i]=M[k][-1]
    return x
def rates(A,b,x): return [b[i]+sum(A[i][j]*x[j] for j in range(len(b))) for i in range(len(b))]
def is_cycle(A,b,cyc):
    """True iff every support is an equilibrium with positive residents and consecutive ones are strict IG edges"""
    b=[F(v) for v in b]; X=[equilibrium(A,b,I) for I in cyc]; R=[rates(A,b,x) for x in X]
    if any(x[i]<=0 for x,I in zip(X,cyc) for i in I) or len(set(map(frozenset,cyc)))<len(cyc): return False
    for k in range(len(cyc)):
        l=(k+1)%len(cyc); I,J=set(cyc[k]),set(cyc[l])
        if any(R[k][j]<=0 for j in J-I) or any(R[l][i]>=0 for i in I-J): return False
    return True
