import numpy as np, itertools
def gen(adj,th,q=2):
    n=len(adj);N=q**n;L=np.zeros((N,N))
    X=list(itertools.product(range(q),repeat=n));ix={x:i for i,x in enumerate(X)}
    for x in X:
        for v in range(n):
            for a in range(q):
                r=th/q+(1-th)*sum(x[u]==a for u in adj[v])/len(adj[v])
                if a!=x[v]: y=x[:v]+(a,)+x[v+1:]; L[ix[x],ix[y]]+=r
    L-=np.diag(L.sum(1)); return L,X
def curv(L,i):
    N=len(L)
    def G(z):
        M=np.zeros((N,N))
        for y in np.nonzero(L[z])[0]:
            if y!=z: d=np.zeros(N);d[y]=1;d[z]-=1;M+=.5*L[z,y]*np.outer(d,d)
        return M
    g=G(i);g2=.5*sum(L[i,y]*G(y) for y in np.nonzero(L[i])[0]);h=g@L;g2=g2-.5*(h+h.T)
    S=[y for y in range(N) if np.abs(g2[y]).max()>1e-13 or np.abs(g[y]).max()>1e-13]
    g=g[np.ix_(S,S)];g2=g2[np.ix_(S,S)]
    lo,hi=-50,5
    for _ in range(45):
        k=(lo+hi)/2
        if np.linalg.eigvalsh(g2-k*g)[0]>-1e-9: lo=k
        else: hi=k
    return lo
def star(k): return [list(range(1,k+1))]+[[0]]*k
def cyc(n): return [[(i-1)%n,(i+1)%n] for i in range(n)]
K=lambda n:[[j for j in range(n) if j!=i] for i in range(n)]
K33=[[3,4,5]]*3+[[0,1,2]]*3
for nm,A in (('C4',cyc(4)),('C5',cyc(5)),('C6',cyc(6)),('K4',K(4)),('star3',star(3)),('star5',star(5)),('K33',K33)):
    for th in (.9,.5,.3,.1,.03):
        L,X=gen(A,th); c=[curv(L,i) for i in range(len(X)//2)]
        j=int(np.argmin(c)); print(nm,th,'min curvature %.4f'%min(c),X[j])
