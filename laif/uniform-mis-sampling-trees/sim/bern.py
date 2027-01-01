"""Exact certificate for Lemma 1: all Bernstein coefficients of 2*P[i,l]*P[j,k] - P[i,k]*P[j,l] on [0,1]^9 are nonnegative (integer arithmetic)."""
import numpy as np, itertools, sys
NV=9  # variables t0..t4 (0..4), u1..u4 (5..8)
def var(i):
    a=np.zeros((3,)*NV,dtype=object); idx=[0]*NV; a[tuple(idx)]=0; idx[i]=1; a[tuple(idx)]=1; return a
def const(c):
    a=np.zeros((3,)*NV,dtype=object); a[(0,)*NV]=c; return a
def mul(p,q):  # product, truncating is safe only if degrees stay <=2 per var; we check
    out=np.zeros((3,)*NV,dtype=object)
    P=[(i,p[i]) for i in zip(*np.nonzero(p))]; Q=[(j,q[j]) for j in zip(*np.nonzero(q))]
    for i,a in P:
        for j,b in Q:
            k=tuple(x+y for x,y in zip(i,j)); assert max(k)<=2; out[k]+=a*b
    return out
one=const(1)
def Mmat(j):
    t=var(j) if j>=0 else None
    if j==0: r=one
    else:
        u=var(4+j); r=t+u-mul(t,u)
    return [[const(0),r,r],[one,one-t,const(0)],[const(0),t,const(0)]]
def matmul(A,B):
    return [[sum((mul(A[i][m],B[m][k]) for m in range(3)),const(0)) for k in range(3)] for i in range(3)]
P=Mmat(0)
for j in range(1,5): P=matmul(P,Mmat(j))
def bern(c):
    b=c.copy()
    for ax in range(NV):
        b=np.moveaxis(b,ax,0); c0,c1,c2=b[0],b[1],b[2]
        b=np.stack([2*c0, 2*c0+c1, 2*(c0+c1+c2)]); b=np.moveaxis(b,0,ax)   # scaled by 2 per axis (positive)
    return b
worst=None; ok=True
for i,j,k,l in itertools.product(range(3),repeat=4):
    if i==j or k==l: continue
    poly=2*mul(P[i][l],P[j][k])-mul(P[i][k],P[j][l])
    B=bern(poly); mn=min(B.flat)
    if mn<0: ok=False; print('NEG',i,j,k,l,mn)
print('all Bernstein coefficients nonnegative:',ok)
assert ok
