"""Checks two algebraic steps of the all-depth proof."""
import numpy as np
from numpy.linalg import svd, matrix_rank, norm, qr, inv
rng=np.random.default_rng(3); R=lambda *s: rng.standard_normal(s)
def prod(Bs,n):
    P=np.eye(n)
    for B in Bs: P=B@P
    return P
def col(M,tol=1e-9):
    U,s,_=svd(M); return U[:,:(s>tol).sum()]
def null(M,tol=1e-9):
    U,s,V=svd(M); return V[(s>tol).sum():].T
def variation(Bq,B):
    """b supported in slots 1..k with dT_k[b]=T_k, k = first index with T_k(q)=0."""
    d=len(B); e=[B[0].shape[1]]+[x.shape[0] for x in B]
    Tq=[prod(Bq[:i],e[0]) for i in range(d+1)]; T=[prod(B[:i],e[0]) for i in range(d+1)]
    k=next(i for i in range(d+1) if norm(Tq[i])<1e-9)
    Z=[None]*(k+1); Z[k]=np.eye(e[k])
    for i in range(k,0,-1):
        # preimage of span Z_i under B_i(q)
        A=np.hstack([Bq[i-1],-Z[i]]); N=null(A)[:e[i-1]]; W=col(N) if N.size else np.zeros((e[i-1],0))
        U=col(Tq[i-1]); C=np.zeros((e[i-1],0))
        for c in range(W.shape[1]):
            t=np.hstack([U,C,W[:,c:c+1]])
            if matrix_rank(t,1e-8)==t.shape[1]: C=np.hstack([C,W[:,c:c+1]])
        assert U.shape[1]+C.shape[1]==e[i-1]; Z[i-1]=C
    P=[]
    for i in range(k+1):
        F=col(Tq[i].T); M=T[i]@F
        P.append(np.hstack([M,np.zeros_like(Z[i])])@inv(np.hstack([M,Z[i]])) if M.shape[1] else np.zeros((e[i],e[i])))
    b=[B[i-1]@P[i-1]-P[i]@B[i-1] if i<=k else np.zeros_like(B[i-1]) for i in range(1,d+1)]
    return b,k
bad=0;worst=0;cnt=0;maxb=0
for trial in range(4000):
    d=rng.integers(2,7); e=rng.integers(1,4,d+1); Bq=[]
    for i in range(d):
        r=rng.integers(0,min(e[i],e[i+1])+1); Bq.append(R(e[i+1],r)@R(r,e[i]) if r else np.zeros((e[i+1],e[i])))
        if i and rng.random()<.6:   # force B_i B_{i-1}=0
            K=null(Bq[i-1].T); Bq[i]=R(e[i+1],K.shape[1])@K.T if K.shape[1] else np.zeros((e[i+1],e[i]))
    T=[prod(Bq[:i],e[0]) for i in range(d+1)]; S=[prod(Bq[i:],e[i]) for i in range(d+1)]
    if any(norm(S[i])>1e-9 and norm(T[i-1])>1e-9 for i in range(1,d+1)) or norm(T[d])>1e-9: continue
    cnt+=1; h=1e-3; B=[x+h*R(*x.shape) for x in Bq]
    b,k=variation(Bq,B)
    ct,k2=variation([x.T for x in Bq[::-1]],[x.T for x in B[::-1]]); c=[x.T for x in ct[::-1]]; l=d+1-k2
    assert k<l
    K=prod(B,e[0]); f=lambda V,i: prod(B[:i]+[V]+B[i+1:],e[0])
    ref=np.prod([1+norm(x) for x in B])
    for v in(b,c): assert norm(sum(f(v[i],i) for i in range(d))-K)<1e-10*ref**2
    dd=sum(prod(B[:i]+[b[i]]+B[i+1:j]+[c[j]]+B[j+1:],e[0]) for i in range(k) for j in range(l-1,d))
    assert norm(dd-K)<1e-10*ref**2
    maxb=max(maxb,max(norm(x) for x in b+c)/h); 
    if norm(K)>1e-14: worst=max(worst,max(norm(f(v[i],i)) for v in(b,c) for i in range(d))/norm(K))
print(cnt,"chains; largest |b|/h",round(maxb,1),"largest slot/|K|",round(worst,1))
