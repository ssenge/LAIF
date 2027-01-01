# Checks for proofs/PROOFS.md: spectral bounds, mean-walk bounds, entropy bound, and a simulation of Theorem 3.
import numpy as np, networkx as nx, random, math
def lap(G): return nx.laplacian_matrix(G,nodelist=sorted(G)).toarray().astype(float)
def dist(w,U,E,t,x): # exact L1 distance of the mean after t steps from x
    return np.abs(U@((1-w/(2*E))**t*U[x])-1/len(w)).sum()

print("Theorem 1: tree + clique")
for h in range(2,10):
    m=2**h; G=nx.complete_graph(range(2*m-1,3*m-1))
    G.add_edges_from((v,(v-1)//2) for v in range(1,2*m-1)); G.add_edges_from((m-1+i,2*m-1+i) for i in range(m))
    n=len(G); E=G.number_of_edges(); assert n==3*m-1 and 2*E==m*m+5*m-4 and nx.is_connected(G)
    w,U=np.linalg.eigh(lap(G)); assert 1/8<=w[1]<=2*n/(n-1)+1e-9
    for eta in (.3,.5,.8):
        t=int((1-eta)*E*h); assert dist(w,U,E,t,0)>=2*(1-4/(eta**2*h)-2**(-eta*h/2))-1e-9
    lo,hi=0,10**9
    while hi-lo>1: mid=(lo+hi)//2; lo,hi=(mid,hi) if dist(w,U,E,mid,0)>1 else (lo,mid)
    print(h,n,"lam2 %.3f"%w[1],"t_mean(1)/max(gamma,n ln n) %.2f"%(hi/max(E/w[1],n*math.log(n))))

print("Theorem 2: subdivided cubic graph")
for m,l in ((16,2),(32,4),(64,4),(64,8),(128,6),(256,4)):
    H=nx.random_regular_graph(3,m,seed=1); assert nx.is_connected(H)
    lam=np.linalg.eigvalsh(lap(H))[1]; G=nx.Graph(); k=m
    for u,v in H.edges:
        p=[u]+list(range(k,k+l-1))+[v]; k+=l-1; nx.add_path(G,p)
    n=len(G); E=G.number_of_edges(); assert n==k==m+3*m*(l-1)//2 and 2*E==3*m*l
    w,U=np.linalg.eigh(lap(G)); assert 1/(l*l*(1+7/lam))<=w[1]<=math.pi**2/l**2
    for r in range(5,12):
        t=int(E*l*l*r/12); assert dist(w,U,E,t,0)>=2*(1-4/r-3*2**r/m)-1e-9
    print(m,l,n,"lam %.3f"%lam,"lam2*l^2 %.3f"%(w[1]*l*l))

print("Theorem 3: Hamming square + small clique")
def sizes(q,s): return q*q+q*s, q*q*(q-1), q*q*s, q*s*(q*s-1)//2
for q,s in ((3,2),(4,2),(6,4),(8,5),(12,7)):
    G=nx.Graph(); A=lambda i,j:i*q+j; B=lambda i,k:q*q+i*s+k
    for i in range(q):
        for j in range(q):
            for k in range(j): G.add_edge(A(i,j),A(i,k)); G.add_edge(A(j,i),A(k,i))
            for k in range(s): G.add_edge(A(i,j),B(i,k))
    G.add_edges_from((u,v) for u in range(q*q,q*q+q*s) for v in range(q*q,u))
    n,a,ab,bb=sizes(q,s); E=a+ab+bb; assert len(G)==n and G.number_of_edges()==E
    w=np.linalg.eigvalsh(lap(G)); assert q/3<=w[1]<=6*q
def lumped(q,s): # orbits of x=(0,0): x, rest of row, rest of column, other A, B-group 0, other B
    c=np.array([1,q-1,q-1,(q-1)**2,s,(q-1)*s],float); R=np.zeros((6,6))  # R[i,j]=edges from a vertex of i to class j
    R[0]=[0,q-1,q-1,0,s,0]; R[1]=[1,q-2,0,q-1,s,0]; R[2]=[1,0,q-2,q-1,0,s]; R[3]=[0,1,1,2*q-4,0,s]
    R[4]=[1,q-1,0,0,s-1,(q-1)*s]; R[5]=[0,0,1,q-1,s,(q-1)*s-1]
    assert np.allclose(c[:,None]*R,(c[:,None]*R).T)
    return c,R
def mean_time(q,s,eps):
    c,R=lumped(q,s); n,*e=sizes(q,s); E=sum(e); P=np.eye(6)+(R-np.diag(R.sum(1)))/(2*E)
    d=lambda t:np.abs(np.linalg.matrix_power(P,t)[0]-c/n).sum()
    lo,hi=0,10**9
    while hi-lo>1: mid=(lo+hi)//2; lo,hi=(mid,hi) if d(mid)>eps else (lo,mid)
    return hi
def sim(q,s,rng,eps):
    n,a,ab,bb=sizes(q,s); E=a+ab+bb; L=math.log2(n); v=[0.]*n; v[0]=1.; rr=rng.randrange; t=0; step=max(1,E//(4*q)); out=[]
    while True:
        x=np.array(v); D=np.abs(x-1/n).sum(); out.append((t,D))
        if D<=eps: return t,out
        for _ in range(step):
            u=rr(E)
            if u<a:
                i=rr(q); j=rr(q); k=rr(q-1); k+=k>=j
                y,z=(i*q+j,i*q+k) if u%2 else (j*q+i,k*q+i)
            elif u<a+ab: i=rr(q); y=i*q+rr(q); z=q*q+i*s+rr(s)
            else: y=rr(q*s); z=rr(q*s-1); z+=z>=y; y+=q*q; z+=q*q
            v[y]=v[z]=(v[y]+v[z])/2
        t+=step
rng=random.Random(1)
for q in (8,16,32,64,128,256):
    s=math.ceil(q**.75); n,*e=sizes(q,s); E=sum(e); runs=[sim(q,s,rng,.5) for _ in range(20 if q<64 else 3)]
    L=math.log2(n)
    for i in range(min(len(r[1]) for r in runs)): # averaged distance against the proved lower bound
        t=runs[0][1][i][0]; D=np.mean([r[1][i][1] for r in runs])
        assert D>=2*(1-s*t/(2*E)-(4*(q-1)+s)*t/(E*L)-n**-.5)-.05
    T=np.mean([r[0] for r in runs]); M=mean_time(q,s,.5)
    print(q,s,n,"T_avg*q/E %.2f"%(T*q/E),"T_mean*q/E %.2f"%(M*q/E),"ratio %.2f"%(T/M),"n ln n*q/E %.2f"%(n*math.log(n)*q/E),flush=True)
print("all asserts passed")
