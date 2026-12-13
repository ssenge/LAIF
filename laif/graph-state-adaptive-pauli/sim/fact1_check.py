# Asserts Fact 1 over F2: symmetric M of rank R has a nonsingular principal R x R submatrix B, and
# M = M[:,B] M[B,B]^{-1} M[B,:]; checked on random sparse symmetric matrices with random diagonal.
import numpy as np
def rref_rank(M):
    M=M.copy()%2; r=0; rows,cols=M.shape; piv=[]
    for c in range(cols):
        p=next((i for i in range(r,rows) if M[i,c]),None)
        if p is None: continue
        M[[r,p]]=M[[p,r]]
        for i in range(rows):
            if i!=r and M[i,c]: M[i]^=M[r]
        piv.append(c); r+=1
    return r
def inv_f2(M):
    n=M.shape[0]; A=np.concatenate([M%2,np.eye(n,dtype=np.uint8)],1)
    for c in range(n):
        p=next(i for i in range(c,n) if A[i,c]); A[[c,p]]=A[[p,c]]
        for i in range(n):
            if i!=c and A[i,c]: A[i]^=A[c]
    return A[:,n:]
rng=np.random.default_rng(0)
for trial in range(300):
    n=rng.integers(2,14); U=(rng.random((n,n))<rng.uniform(0.1,0.6)).astype(np.uint8)
    M=np.triu(U,1); M=(M+M.T)%2; M[np.diag_indices(n)]=rng.integers(0,2,n)
    R=rref_rank(M)
    # greedy basis of row space
    B=[]
    for i in range(n):
        if rref_rank(M[B+[i]])>len(B): B.append(i)
    assert len(B)==R
    if R==0: continue
    MB=M[np.ix_(B,B)]; assert rref_rank(MB)==R
    rec=(M[:,B].astype(int)@inv_f2(MB).astype(int)@M[B,:].astype(int))%2
    assert (rec==M).all()
print("ok")
