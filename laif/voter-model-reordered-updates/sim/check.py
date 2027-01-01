"""Voter model with random adjacent swaps of the update sequence: exact count of pivotal swaps."""
import numpy as np, random
def hub_graph(m, D, rng):
    while True:                                   # random 3-regular simple connected graph on m vertices, then a hub m
        s=[v for v in range(m) for _ in range(3)]; rng.shuffle(s)
        E={tuple(sorted(e)) for e in zip(s[::2],s[1::2])}
        if len(E)==3*m//2 and all(a!=b for a,b in E): break
    return m+1, sorted(E)+[(b,m) for b in rng.sample(range(m),D)]
def meeting(n,E):
    """h(u,v): expected number of steps until two walkers meet; a step picks a directed edge (x,y) and moves walkers at y to x."""
    L=np.zeros((n,n))
    for a,b in E: L[a,b]-=1; L[b,a]-=1; L[a,a]+=1; L[b,b]+=1
    K=np.kron(L,np.eye(n))+np.kron(np.eye(n),L)
    off=[i for i in range(n*n) if i//n!=i%n]
    h=np.zeros(n*n); h[off]=np.linalg.solve(K[np.ix_(off,off)],2*len(E)*np.ones(len(off)))
    return h.reshape(n,n), np.linalg.eigvalsh(L)[1]
def image(X,order):                               # trace X back through entries, last entry first
    for a,b in reversed(order):
        if X==b: X=a
    return X
def Q(n,E,h):
    A=E+[(b,a) for a,b in E]; s=0.
    for e in A:                                   # only pairs sharing a vertex matter
        for f in A:
            if e!=f and set(e)&set(f):
                for X in {e[1],f[1]}: s+=h[image(X,[e,f]),image(X,[f,e])]
    return s/n/len(A)**2
def simulate(n,E,t,runs,rng):
    """Two dictators differ: run until both orders agree on one source; sequence swapped at rate one up to time t."""
    A=E+[(b,a) for a,b in E]; N=40*n*len(E)//2; bad=0
    for _ in range(runs):
        w=[rng.choice(A) for _ in range(N)]; w2=w[:]
        for _ in range(np.random.poisson(t*(N-1))):
            i=rng.randrange(N-1); w2[i],w2[i+1]=w2[i+1],w2[i]
        out=[]
        for s in (w,w2):
            o=list(range(n))
            for a,b in s: o[b]=o[a]
            assert len(set(o))==1; out.append(o[0])
        bad+=out[0]!=out[1]
    return bad/runs
def Q_formula(n,E,h):                            # Lemma 1
    N=[[] for _ in range(n)]
    for a,b in E: N[a].append(b); N[b].append(a)
    return sum(sum(h[a,c] for a in N[b] for c in N[b])+2*len(N[b])*sum(h[a,b] for a in N[b]) for b in range(n))/(4*n*len(E)**2)
if __name__=="__main__":
    rng=random.Random(1); np.random.seed(1)
    for m,D in ((8,2),(16,4),(36,6),(48,7),(48,24),(48,48)):
        n,E=hub_graph(m,D,rng); h,lam=meeting(n,E); M=len(E)
        assert abs(sum(h[a,b] for a,b in E)*2-M*n*(n-1))<1e-6*M*n*n      # identity: mean over edges is n(n-1)/2
        d=np.zeros(n); 
        for a,b in E: d[a]+=1; d[b]+=1
        q=Q(n,E,h); assert abs(q-Q_formula(n,E,h))<1e-9 and h.max()<=10*n*M/lam; assert q<=8*(d@d)/(lam*M)
        print(f"n={n} hub={D} Q={q:.3f}  n*Delta/|E|={n*d.max()/M:.2f}  sum d^2/|E|={d@d/M:.2f} gap={lam:.2f}")
        if m<=16:
            p=simulate(n,E,.02,20000,rng); print("   simulated",p,"<= t*Q =",.02*q); assert p<=.02*q+4*(.02*q/20000)**.5
