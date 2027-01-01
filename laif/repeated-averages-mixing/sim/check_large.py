import numpy as np, networkx as nx, math, random
from scipy.linalg import expm
rng=np.random.default_rng(5)
gap=lambda G: np.linalg.eigvalsh(nx.laplacian_matrix(G).toarray().astype(float))[1]
# 1 graphs from scratch, smallest cases included
for h in range(1,8):
    m=2**h; G=nx.balanced_tree(2,h); lv=[v for v in G if nx.shortest_path_length(G,0,v)==h]
    G=nx.Graph(G); G.add_edges_from((('c',i),('c',j)) for i in range(m) for j in range(i)); G.add_edges_from((v,('c',i)) for i,v in enumerate(lv))
    n,E=len(G),G.size(); assert (n,2*E)==(3*m-1,m*m+5*m-4) and nx.is_connected(G) and min(d for _,d in G.degree)==2
    assert 1/8<=gap(G)<=2*n/(n-1)+1e-9
for H in (nx.complete_graph(4),nx.petersen_graph(),nx.complete_bipartite_graph(3,3),nx.random_regular_graph(3,40,seed=3)):
    lam=gap(H);m=len(H)
    for l in (2,3,5,9):
        G=nx.Graph()
        for u,v in H.edges: nx.add_path(G,[u]+[(u,v,i) for i in range(1,l)]+[v])
        assert len(G)==m+3*m*(l-1)//2 and G.size()==3*m*l//2 and 1/(l*l*(1+7/lam))<=gap(G)<=math.pi**2/l**2+1e-12
for q in range(3,11):
    s=math.ceil(q**.75); K=nx.complete_graph(q); G=nx.Graph(nx.cartesian_product(K,K)); assert abs(gap(G)-q)<1e-8
    B=[('b',i,k) for i in range(q) for k in range(s)]
    G.add_edges_from((a,b) for a in B for b in B if a<b); G.add_edges_from((b,(b[1],j)) for b in B for j in range(q))
    n,E=len(G),G.size(); assert s<=q and n==q*q+q*s and E==q*q*(q-1)+q*q*s+q*s*(q*s-1)//2 and q/3<=gap(G)<=6*q
print("graphs ok")
# 2 Lemma: exact one-step drift and domination, random graphs/sets/states
ent=lambda w:-sum(x*math.log2(x) for x in w if x>0)
worst=0
for _ in range(400):
    G=nx.gnp_random_graph(12,rng.uniform(.2,.9),seed=int(rng.integers(1e9))); Es=list(G.edges)
    if not Es: continue
    A=set(rng.choice(12,int(rng.integers(1,13)),replace=False).tolist())
    D=max(sum(z in A for z in G[y]) for y in A); s=max(sum(z not in A for z in G[y]) for y in A)
    w=np.zeros(12); w[list(A)]=rng.dirichlet(np.full(len(A),rng.choice([.05,.5,5])))*rng.uniform(.01,1); v=w+rng.uniform(0,.1,12)
    dH=dW=0
    for a,b in Es:
        x=w.copy(); y=v.copy(); y[a]=y[b]=(v[a]+v[b])/2
        if a in A and b in A: x[a]=x[b]=(w[a]+w[b])/2
        elif a in A: x[a]/=2
        elif b in A: x[b]/=2
        assert (x<=y+1e-12).all(); dH+=(ent(x)-ent(w))/len(Es); dW+=(w.sum()-x.sum())/len(Es)
    W=w.sum(); assert dW<=s*W/(2*len(Es))+1e-12 and dH<=(D+s/2)*W/len(Es)+1e-12
    if D+s: worst=max(worst,dH/((D+s/2)*W/len(Es)))
print("lemma drift ok, max ratio %.3f"%worst)
# 3 Thm 1(b): depth chain is exact from the root; time unit |E|; non-vacuous h
for h in (50,200,600):
    Q=np.zeros((h+2,h+2)); c=[2.**k for k in range(h+1)]+[2.**h]; N=sum(c)
    for k in range(h): Q[k,k+1]=1; Q[k+1,k]=.5
    Q[h,h+1]=.5; Q[h+1,h]=.5; Q-=np.diag(Q.sum(1)); pi=np.array(c)/N
    for eta in (.2,.3,.5,.8):
        d=np.abs(expm(Q*(1-eta)*h)[0]-pi).sum(); b=2*(1-4/(eta**2*h)-2**(-eta*h/2)); assert d>=b-1e-7
    f=lambda T:np.abs(expm(Q*T)[0]-pi).sum(); lo,hi=0,20*h
    while hi-lo>.5: mid=(lo+hi)/2; lo,hi=(mid,hi) if f(mid)>.5 else (lo,mid)
    print("T1 h",h,"bound(.3) %.3f"%(2*(1-4/(.09*h)-2**(-.15*h))),"t_mean(.5)/(|E|h) %.2f"%(hi/h))
# 4 Thm 2(b): P(tau<=T)<=1/2, T=|E|l^2/3 (time unit |E|)
for l in (2,3,5,20,100):
    Q=np.zeros((l+1,l+1)); Q[0,1]=1.5
    for i in range(1,l): Q[i,i+1]=Q[i,i-1]=.5
    Q-=np.diag(Q.sum(1)); x=expm(Q*l*l/3)[0,l]; assert x<=.5; print("T2 l",l,"P(tau<=T) %.3f"%x)
# 5 Thm 3(b): all start types (A and B), large q, against the coupling bound
def chains(q,s):
    a=np.array([1,q-1,q-1,(q-1)**2,s,(q-1)*s],float)
    Ra=[[0,q-1,q-1,0,s,0],[1,q-2,0,q-1,s,0],[1,0,q-2,q-1,0,s],[0,1,1,2*q-4,0,s],[1,q-1,0,0,s-1,(q-1)*s],[0,0,1,q-1,s,(q-1)*s-1]]
    b=np.array([1,s-1,(q-1)*s,q,q*(q-1)],float)  # u, rest of group 0, other B, row 0, other A
    Rb=[[0,s-1,(q-1)*s,q,0],[1,s-2,(q-1)*s,q,0],[1,s-1,(q-1)*s-1,0,q],[1,s-1,0,q-1,q-1],[0,0,s,1,2*q-3]]
    for c,R in ((a,Ra),(b,Rb)):
        R=np.array(R,float); F=c[:,None]*R; assert np.allclose(F,F.T); yield c,R
for q in (100,1000,10**4,10**5):
    s=math.ceil(q**.75); n=q*q+q*s; E=q*q*(q-1)+q*q*s+q*s*(q*s-1)//2
    for K in (1,2,4,6):
        t=2*math.ceil(K*2*E/q); bd=2*(3*math.exp(-K)+2*(K+1)*s/q)+2*s/q; ds=[]
        for c,R in chains(q,s):
            P=np.eye(len(c))+(R-np.diag(R.sum(1)))/(2*E); M=np.linalg.matrix_power(P,t); ds.append(np.abs(M[0]-c/n).sum())
        assert max(ds)<=bd
        if K==4: print("T3 q",q,"d from A,B at t=16E/q",["%.2e"%x for x in ds],"bound %.2f"%bd,"E/(q^2s^2/2) %.2f"%(E/(q*q*s*s/2)),"n ln n q/E %.3f"%(n*math.log(n)*q/E))
# 6 source Thm 1 extended to eps in [1,2): star from a leaf
n=2**13; r=random.Random(2); v=[0.]*n; v[1]=1.; L=math.log2(n); d=.3; out=[]
for t in range(1,12*n+1):
    i=r.randrange(1,n); v[0]=v[i]=(v[0]+v[i])/2
    if t%n==0:
        D=np.abs(np.array(v)-1/n).sum(); b=2*(1-2*t/((1-d)*n*L)-n**-d); out.append("%.2f/%.2f"%(D,b))
print("star single run dist/bound at t=n..12n:",*out)
