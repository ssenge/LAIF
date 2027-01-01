"""Numerical checks for the proofs (finite instances only, not a proof)."""
import sys
sys.argv=["x","3","5","1","0","7"]
import numpy as np, search as s
rng=np.random.default_rng(3)
def setp(p,k): s.p=p; s.k=k
phi=lambda x,p:np.sign(x)*abs(x)**(p-1)

# 1. Theorem A, upper half: clipped iteration between w_A and M-w_B gives |Sf-f|<=1 and osc>=min(W_A,W_B)
# 2. Theorem B: Poincare bounds Phi<=C H^{p/2} (p<2), C H^{p-1} (p>=2), on random f
def w_of(C,A):                                  # plain monotone iteration
    x=np.zeros(len(C))
    for _ in range(4000):
        y=np.where(A,0,1+s.S(C,x))
        if abs(y-x).max()<1e-9:return y
        x=y
    return None
def graph(k):
    while 1:
        C=np.triu(rng.random((k,k))<.5,1)*1.;C=C+C.T
        if (np.linalg.matrix_power(C+np.eye(k),k)>0).all():return C
for p in (1.3,1.6,3.,4.):
    worst=0;solver=0
    for _ in range(5):
        k=5;C=graph(k);setp(p,k);H=0
        for b in range(1,2**(k-1)):
            A=np.array([(b>>i)&1 for i in range(k)],bool);a,c=w_of(C,A),w_of(C,~A)
            assert a is not None and c is not None
            M=max(a.max(),c.max());f=a.copy();g2=M-c
            assert (a<=g2+1e-7).all()
            for _ in range(4000):
                f2=np.maximum(f,s.S(C,f)-1)
                if abs(f2-f).max()<1e-10:break
                f=f2
            assert abs(s.S(C,f)-f).max()<=1+1e-6 and (f<=g2+1e-6).all()
            assert np.ptp(f)>=min(a.max(),c.max())-1e-6
            H=max(H,min(a.max(),c.max()))
            if b==1:
                x=s.W(C,A)
                if x is not None: assert abs(x-a.max())<2e-2*a.max();solver+=1
        for _ in range(200):                    # any f: osc/defect <= 2 max_A min, and Poincare
            f=rng.random(k)**rng.choice([1,4]);assert np.ptp(f)/abs(s.S(C,f)-f).max()<=2*H+1e-6
            E=(C*abs(f[:,None]-f)**p).sum()/2
            V=min((C.sum(1)*abs(f-t)**p).sum() for t in np.linspace(0,1,41))
            worst=max(worst,V/E/H**(p/2 if p<2 else p-1))
    print("p",p,"max Phi-quotient/H^power",round(worst,3),"solver cross-checks",solver);assert worst<10 and solver

# 3. discrete Picone inequality and its remainder (Lemma 3)
for p in (1.2,1.5,2.,3.):
    r=rng.random(400000)*3;t=np.exp(rng.normal(size=400000)*2)
    P=abs(1-r)**p-phi(1-t,p)*(1-r**p*t**(1-p));assert P.min()>-1e-9*(1+t**(1-p)).max()
    rho=np.minimum(1,abs(1-t));near=1+.02*(p-1)*rho*(2*rng.random(len(t))-1)
    P=abs(1-near)**p-phi(1-t,p)*(1-near**p*t**(1-p));c=(P/rho**p).min();print("Picone p",p,"c",round(c,4));assert c>0

# 4. Theorem D: layered graph with a hub (reduced to one value per layer; row u holds neighbour counts)
for p in (3.,4.,6.):
    q=p/(p-1);rows=[]
    for L in (6,12,24):
        m=int(np.ceil(L**p));k=2*L+1;C=np.zeros((k,k))
        for i in range(2*L):
            if i:C[i,i-1]=m
            if i<2*L-1:C[i,i+1]=m
            C[i,-1]=1;C[-1,i]=m
        setp(p,k);j=np.arange(1,2*L);sl=(np.minimum(j,2*L-j)/m)**(1/(p-1))
        x=np.concatenate([[0],np.cumsum(sl)]);x-=x.mean();f=np.append(x,0.)
        loc=lambda y:(C*abs(y[:,None]-f)**p).sum(1)
        mult=np.append(np.full(2*L,m),1.);D=mult*(loc(f)-loc(s.S(C,f)))
        E=(mult*loc(f)).sum()/2;lam=D.sum()/E
        theta=1/(1+(2*m)**(1/(p-1)))
        for _ in range(300):
            y=rng.random(k)**rng.choice([.2,1,5]);assert abs(s.S(C,y)-y).max()>=theta/2*np.ptp(y)-1e-9
        T=max(s.half(C,y) or 0 for y in (f,np.sign(f),np.append(np.ones(2*L),0.)))
        assert 0<T<=3/theta
        rows.append((L,lam*L**2,theta*L**q,T/L**q,T*lam))
    print("p",p,[tuple(np.round(r,3)) for r in rows])
    assert max(r[1] for r in rows)<40 and rows[-1][4]<rows[0][4]

# 5. the asynchronous process on the full hub graph: contraction bound per update, and time
p=4.;L=3;m=81;n=2*L*m+1;q=p/(p-1);th=1/(1+(2*m)**(1/(p-1)))
def mean(y):
    lo,hi=y.min(),y.max()
    for _ in range(36):
        x=(lo+hi)/2
        if phi(x-y,p).sum()>0:hi=x
        else:lo=x
    return (lo+hi)/2
x=np.repeat(np.linspace(-1,1,2*L),m);z=0.;t=0
while max(x.max(),z)-min(x.min(),z)>1:
    u=rng.integers(n);t+=1
    if u==n-1:z=mean(x);continue
    l=u//m;nb=np.concatenate([x[max(0,(l-1)*m):l*m],x[(l+1)*m:(l+2)*m],[z]])
    M,mi=max(x.max(),z),min(x.min(),z);v=mean(nb)
    assert mi+th*(z-mi)-1e-8<=v<=M-th*(M-z)+1e-8
    x[u]=v
print("async halving time/(n log n /theta)",round(t*th/n/np.log(n),3));assert t<=10*n*np.log(n)/th
print("ALL OK")
