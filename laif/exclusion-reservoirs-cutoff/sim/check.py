# Exact checks (matrix exponentials) of the main inequalities in proofs/PROOFS.md. Small weighted graphs, 2-5 sites.
import numpy as np, itertools, math
from scipy.linalg import expm
rng=np.random.default_rng(5)
def system(n,lo=0.,hi=1.,sc=1.5):
    W=np.zeros((n,n))
    for i in range(1,n):
        j=int(rng.integers(0,i)); W[i,j]=W[j,i]=10**rng.uniform(-sc,sc)
    for i in range(n):
        for j in range(i):
            if W[i,j]==0 and rng.random()<.4: W[i,j]=W[j,i]=10**rng.uniform(-sc,sc)
    xi=np.where(rng.random(n)<.5,10**rng.uniform(-sc,sc,n),0); xi[int(rng.integers(n))]=1
    h=rng.uniform(lo,hi,n)
    if rng.random()<.4: h=np.where(rng.random(n)<.5,lo,hi)
    N=1<<n; Q=np.zeros((N,N))
    for s in range(N):
        for i in range(n):
            for j in range(i):
                if (s>>i&1)!=(s>>j&1): Q[s,s^(1<<i)^(1<<j)]+=W[i,j]
            Q[s,s^(1<<i)]+=xi[i]*(1-h[i] if s>>i&1 else h[i])
    Q-=np.diag(Q.sum(1)); return W-np.diag(W.sum(1)+xi),Q
def weights(n,p,U=None):            # product start and its derivative in the common label of the sites U
    N=1<<n; w=np.ones(N); d=np.zeros(N)
    for s in range(N):
        fac=[p[i] if s>>i&1 else 1-p[i] for i in range(n)]; w[s]=np.prod(fac)
        if U is not None: d[s]=sum((1 if s>>i&1 else -1)*np.prod(fac[:i]+fac[i+1:]) for i in U)
    return w,d
mx=dict(c3=0.,neg=0.,root=0.,ratio=0.,growth=0.)
for trial in range(160):
    n=int(rng.integers(2,6)); N=1<<n; L,Q=system(n); one=np.ones(n); G=np.linalg.inv(-L); tau=G.sum(1).max(); lam=np.linalg.eigvalsh(-L)[0]
    assert lam*tau>=1-1e-9
    st=np.linalg.svd(Q.T)[2][-1]; st=st/st.sum(); bits=np.array([[s>>i&1 for i in range(n)] for s in range(N)],float)
    for c in (.1,.4,1,2.5):
        t=c*tau; P=np.clip(expm(Q*t),0,None); u=expm(L*t)@one; S=u@u; S2=u.sum()
        db=max(.5*abs(P[a]-P[b]).sum() for a in range(N) for b in range(a)); d=max(.5*abs(P[a]-st).sum() for a in range(N))
        # Part 1
        assert S/(1+S)<=db+1e-9 and db<=S2+1e-9 and d>=S/(4+S)-1e-9 and d<=db+1e-9
        assert db>=u.max()-1e-9 and u.max()>=max(1-c,math.exp(-lam*t))-1e-9
        # Part 2, lemmas at a random interior product start, direction = common label of the sites U
        U=[i for i in range(n) if rng.random()<.6] or [0]; p=rng.uniform(.05,.95,n); p[U]=rng.uniform(.05,.95)
        w,dw=weights(n,p,U); mu=w@P; dmu=dw@P
        # Lemma 1: a -> P_a(sigma) is a product of affine functions (generating polynomial real rooted)
        rest=[i for i in range(n) if i not in U]
        for s in range(N):
            co=np.zeros(len(U)+1)
            for e in range(N): co[sum(e>>i&1 for i in U)]+=np.prod([p[i] if e>>i&1 else 1-p[i] for i in rest])*P[e,s]
            co/=co.max()
            if len(U)>=2 and co.min()>1e-7:
                for k in range(1,len(U)): assert co[k]**2>=co[k-1]*co[k+1]*(k+1)*(len(U)-k+1)/(k*(len(U)-k))*(1-1e-6)  # Newton
                r=np.roots(co[::-1]); 
                if len(U)==2: assert abs(r.imag).max()<1e-5*abs(r).max()
        for r in range(n+1):
            for J in itertools.combinations(range(n),r):
                un=[i for i in range(n) if i not in J]
                for val in itertools.product((0,1),repeat=r):
                    ix=np.all(bits[:,list(J)]==np.array(val),axis=1) if r else np.ones(N,bool)
                    Z=mu[ix].sum()
                    if Z<1e-9: continue
                    b=bits[ix]; m=mu[ix]/Z; dm=dmu[ix]/Z-m*dmu[ix].sum()/Z
                    M=m@b; D=dm@b; assert D[un].min(initial=0)>=-1e-7      # monotone conditional probabilities
                    for z,y in itertools.combinations(un,2):
                        e=(b[:,z]*b[:,y]); cc=M[z]*M[y]-m@e; dc=D[z]*M[y]+M[z]*D[y]-dm@e
                        assert cc>=-1e-10
                        assert dc*dc<=4*max(cc,0)*D[z]*D[y]+1e-7, (dc*dc,4*cc*D[z]*D[y])   # Lemma 2
                        if cc*D[z]*D[y]>1e-6: mx['c3']=max(mx['c3'],dc*dc/(4*cc*D[z]*D[y]))
# Gronwall step and the final bound, labels in [k,1-k]
worst=0; wg=0
for trial in range(60):
    n=int(rng.integers(2,6)); N=1<<n; k=rng.choice([.1,.25]); L,Q=system(n,k,1-k); tau=np.linalg.solve(-L,np.ones(n)).max()
    bits=np.array([[s>>i&1 for i in range(n)] for s in range(N)],float)
    for c in (.3,1,2.5,5):
        P=expm(Q*c*tau); u=expm(L*c*tau)@np.ones(n); S=u@u
        db=max(.5*abs(P[a]-P[b]).sum() for a in range(N) for b in range(a)); worst=max(worst,db/math.sqrt(S))
        U=[i for i in range(n) if rng.random()<.6] or [0]; p=rng.uniform(k,1-k,n); p[U]=rng.uniform(k,1-k); w,dw=weights(n,p,U); mu=w@P; dmu=dw@P
        def Dsq(J,z):   # E D_z(sigma_J)^2
            tot=0
            for val in itertools.product((0,1),repeat=len(J)):
                ix=np.all(bits[:,list(J)]==np.array(val),axis=1) if J else np.ones(N,bool); Z=mu[ix].sum(); q=mu[ix]@bits[ix,z]/Z
                tot+=Z*((dmu[ix]@bits[ix,z]-q*dmu[ix].sum())/Z)**2
            return tot
        assert Dsq((),0)<=u[0]**2+1e-9
        for J in itertools.chain.from_iterable(itertools.combinations(range(n),r) for r in range(n)):
            un=[i for i in range(n) if i not in J]; a0=sum(Dsq(J,z) for z in un)
            inc=sum(Dsq(J+(y,),z)-Dsq(J,z) for y in un for z in un if z!=y)
            if a0>1e-12: wg=max(wg,inc/a0); assert inc<=(10/k+1/k**2+8/k**3)*a0+1e-10
# Lemma 3: products of affine functions, grid to endpoints
hit=0
for trial in range(20000):
    e=rng.uniform(0,.01); m=int(rng.integers(2,30)); r=rng.normal(size=m); r-=r.mean()*(1-rng.choice([0,.05])); r*=rng.uniform(0,2)*math.sqrt(e)*8/np.linalg.norm(r)
    r=np.clip(r,-2,2); g=1+rng.uniform(-e,e); F=lambda x:g*np.prod(1+r*(x-.5))
    if max(abs(F(x)-1) for x in (.25,.5,.75))<=e: hit+=1; assert max(abs(F(0)-1),abs(F(1)-1))<=40*e+1e-12
assert hit>1000
# all densities 0, independent sites, start all 1: dbar=1-(1-e^-t)^n stays near 1 although S is tiny (the density condition is needed)
n=10**8; t=.75*math.log(n); assert n*math.exp(-2*t)<2e-4 and 1-math.exp(n*math.log1p(-math.exp(-t)))>.99
# examples: both ends of [tau_hit, tau_hit log n]; independent sites
for n in (10**3,10**6,10**9):
    T=.5*math.log(4*n); assert abs(n*math.exp(-2*T)-.25)<1e-9
    assert math.exp(-4)+(n-1)*math.exp(-4*math.log(n))<.25      # one site at rate 1, the rest at rate log n: T<=2
print("all asserts pass; Lemma 3 cases",hit,"; largest dc^2/(4 c DzDy) =",round(mx['c3'],4),"; largest growth factor",round(wg,3),"; largest dbar/sqrt(S) =",round(worst,3))
