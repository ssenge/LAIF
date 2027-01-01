import numpy as np
def chain(adj):
    d=adj.sum(1); return .5*(np.eye(len(d))+adj/d[:,None]), d/d.sum()
def thit(P,pi):
    n=len(pi); Z=np.linalg.inv(np.eye(n)-P+np.outer(np.ones(n),pi))
    return ((np.diag(Z)[None,:]-Z)/pi[None,:]).max()
def clique(n):
    A=np.zeros((2*n+1,)*2); A[0,1:n+2]=1; A[n+1:,n+1:]=1; A=np.maximum(A,A.T); np.fill_diagonal(A,0); return A
def tree(n):
    a=int(n**.5); A=np.zeros((a+n+2,)*2); A[0,1:a+2]=1; A[a+1,a+2:]=1; return np.maximum(A,A.T)
for name,G,ns in (("clique",clique,(10,20,40,80,160)),("tree",tree,(25,100,400,900))):
    for n in ns:
        A=G(n); P,pi=chain(A); H=int(np.ceil(thit(P,pi)-1e-9)); k=n if name=="clique" else int(n**.5)
        assert H<=6*A.sum()+1 and H>=k
        r=np.zeros(len(pi)); r[0]=1; L=0
        # path: centre (vertex 0) for t<k, then leaf 1
        t=0
        while t<=H and t<50*k: L+=r[0 if t<k else 1]; r=r@P; t+=1
        S=k*pi[0]+(H+1-k)*pi[1]
        assert L>=k/4 and S<=8 and L<=(1+2/pi.min()**.5)*S+1e-9
        # inequality (*)
        Q=np.linalg.matrix_power(P,k); assert (Q<=pi*(1+H/(k+1))+1e-12).all()
        print(name,len(pi),H,round(L,2),round(S,3),"ratio >=",round(L/S,2))
