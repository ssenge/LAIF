"""Exact checks for proofs/PROOFS.md on small graphs (matrix exponentials over all 2^n states)."""
import numpy as np, itertools, math
from scipy.linalg import expm
rng=np.random.default_rng(1)
def graph(name):
    if name=='C5': n=5;E=[(i,(i+1)%5) for i in range(5)]
    if name=='K4': n=4;E=list(itertools.combinations(range(4),2))
    if name=='star5': n=5;E=[(0,i) for i in range(1,5)]
    if name=='path5': n=5;E=[(i,i+1) for i in range(4)]
    if name=='pend': n=4;E=[(0,1),(1,2),(0,2),(2,3)]
    if name=='tree7': n=7;E=[(0,1),(0,2),(1,3),(1,4),(2,5),(2,6)]
    if name=='spider7': n=7;E=[(0,1),(1,2),(0,3),(3,4),(0,5),(5,6)]
    nb=[[] for _ in range(n)]
    for u,v in E: nb[u].append(v);nb[v].append(u)
    return n,nb
def gen(n,nb,a,k,l,dual=False):
    """forward generator; dual: contact process on sets killed at rate a|A|"""
    N=1<<n;L=np.zeros((N,N))
    for x in range(N):
        for v in range(n):
            inf=sum(x>>w&1 for w in nb[v])
            r=k if x>>v&1 else (0 if dual else a)+l*inf
            L[x,x^(1<<v)]+=r;L[x,x]-=r
        if dual:L[x,x]-=a*bin(x).count('1')
    return L
def stat(L):
    N=len(L);A=np.vstack([L.T,np.ones(N)]);return np.linalg.lstsq(A,np.r_[np.zeros(N),1],rcond=None)[0]
def survive(n,nb,a,k,l,q):
    """p_q(v)=P(D^v_q nonempty), base 0: pair chain (eta,D), D subset of healthy"""
    st=[(e,d) for e in range(1<<n) for d in range(1<<n) if not e&d];ix={s:i for i,s in enumerate(st)}
    M=np.zeros((len(st),)*2)
    for (e,d),i in ix.items():
        for v in range(n):
            b=1<<v;ne=sum(e>>w&1 for w in nb[v]);nd=sum(d>>w&1 for w in nb[v])
            out=[]
            if (e|d)&b: out.append((k,(e&~b,d&~b)))
            if not e&b: out.append((a+l*ne,(e|b,d&~b)))
            if not (e|d)&b: out.append((l*nd,(e,d|b)))
            for r,s in out:
                if r: M[i,ix[s]]+=r;M[i,i]-=r
    P=expm(q*M);ne=np.array([d!=0 for e,d in st],float);sz=np.array([bin(d).count('1') for e,d in st],float)
    I=[ix[(0,1<<v)] for v in range(n)]
    return (P@ne)[I],(P@sz)[I]
def const(a,k,l,D):
    c1=min(a,k)/(1+a+k);Em=4/c1**2+8*l*l*D*D/c1
    return 12*(D*D+1)*math.exp(l*D)*Em     # constant of Prop 2 without the rate factor
pars=[(1,1,.2),(1,1,1),(1,1,4),(.3,1,2),(.2,.5,1),(1,.2,3)]
w1=w2=w3=w4=w5=w6=0;loads={};raw=0
for name in ['C5','K4','star5','path5','pend']:
    n,nb=graph(name);D=max(map(len,nb));N=1<<n
    for a,k,l in pars:
        L=gen(n,nb,a,k,l);mu=stat(L);Q=gen(n,nb,a,k,l,True)
        sets=np.arange(N);size=np.array([bin(A).count('1') for A in sets])
        # Theorem 1
        for t in (1,3):
            P=expm(t*L);w1=max(w1,(.5*abs(P-mu).sum(1)).max()/(n*math.exp(-a*t)))
        # J = sup_v int col  from the killed dual; transient states are the nonempty sets
        G=np.linalg.inv(-Q[1:,1:]);has=np.array([[A>>v&1 for v in range(n)] for A in range(1,N)],float)
        sing=[(1<<w)-1 for w in range(n)];tab=(G@has)[sing];J=tab.sum(0).max();loads[name,a,k,l]=round(float(a*J),3)
        for q in (1.,3.):
            p,col=survive(n,nb,a,k,l,q);K=expm(q*Q)[1:,1:]@has
            w2=max(w2,abs(K[sing].sum(0)-col).max())                # duality: col sums two ways
            H=(G@expm(q*Q)[1:,1:]@has)[sing].sum(0)
            w3=max(w3,(H/(J*math.exp(-q/J))).max())                # decay of the tail integral
            # Prop 2 as an operator norm at every x
            P=expm((q+1)*L)
            for x in range(N):
                h=np.array([P[x^(1<<v)]/P[x]-1 for v in range(n)])
                nrm=np.linalg.eigvalsh(h*P[x]@h.T)[-1]
                w4=max(w4,nrm/(const(a,k,l,D)*p.max()));raw=max(raw,nrm/p.max())
        # Theorem 2 at l, if l not huge
        C=const(a,k,l,D)*max(k,a+l*D);ell=2+max(0,J*math.log(2*C*J*J))
        R=expm(min(ell,12)*L)
        for u in (.5,2.):
            for x in rng.integers(0,N,3):
                nu=expm(u*L)[x];nu2=nu@R
                S=(R*nu[:,None]).T@R-np.outer(nu2,nu2)
                S/=np.sqrt(np.outer(nu2,nu2));w5=max(w5,np.linalg.eigvalsh((S+S.T)/2)[-1])
print('Thm 1 max D/(n e^-at)          %.4f (<=1)'%w1)
print('duality error                   %.1e'%w2)
print('tail integral / bound           %.4f (<=1)'%w3)
print('Prop 2 ratio                    %.2e (<=1); norm/p* without constant %.3f'%(w4,raw))
print('Theorem 2 largest variance ratio %.2e (<=0.5)'%w5)
assert w1<=1 and w2<1e-9 and w3<=1+1e-9 and w4<=1 and w5<=.5
for nm in('C5','K4'): assert all(v<=1+1e-9 for (g,*_),v in loads.items() if g==nm)
print('loads aJ:',{k:v for k,v in loads.items() if k[0] in('C5','star5','path5')})
for name in ('tree7','spider7'):
    n,nb=graph(name);N=1<<n;out=[]
    for a,k,l in [(1,1,1),(.2,1,1),(.05,1,1),(.05,1,3),(.01,1,1),(.01,1,10)]:
        Q=gen(n,nb,a,k,l,True);G=np.linalg.inv(-Q[1:,1:]);has=np.array([[A>>v&1 for v in range(n)] for A in range(1,N)],float)
        out.append(round(float(a*(G@has)[[(1<<w)-1 for w in range(n)]].sum(0).max()),3))
    print('loads',name,out)
# Lemmas 5,6: supermartingale V on every state of the abstract path
def path_check(a,k,l,Delta,mode,blocks=4):
    worst=-9
    for a1 in (.9*a,.99*a):
        a2=a-a1;b=k/(k+a1)
        if mode==1: g=l*b/(l+a1);top=1/(Delta-1)
        else: g=k/(k+a1+l*(1-b));top=1/(Delta-1)**2
        if g>=top: continue
        r=(g+top)/2;K0=l/(r*a2)
        if mode==1:
            lw=-K0*math.log(b);Psi_log=math.log(l/r/(l+a1-l*b/r))+lw
            m=blocks
            for i in range(m):                       # visited 0..i, front i
                for O in range(1<<(i+1)):
                    f=lambda S,i_:b**bin(S&((1<<i_)-1)).count('1')
                    c0=math.exp(-Psi_log);Y=f(O,i);z=bin(O).count('1');s=-a*z*(c0+Y)
                    for y in range(i+1):
                        if O>>y&1: s+=k*(f(O&~(1<<y),i)-Y)
                    if O>>i&1: s+=l*((c0+f(O|1<<(i+1),i+1))/r-(c0+Y))
                    worst=max(worst,s/(c0+Y))
        else:
            p1=g;p2=b*p1;W=[1,p1,p2];Psi_log=-math.log((1-p1/r)*r)-K0*math.log(p2)
            for B in range(1,blocks+1):
                for st in itertools.product(range(4),repeat=B):
                    f=lambda s_:math.prod(W[bin(c).count('1')] for c in s_)
                    c0=math.exp(-Psi_log);Y=f(st);z=sum(bin(c).count('1') for c in st);s=-a*z*(c0+Y)
                    for j,c in enumerate(st):
                        for bit in (1,2):
                            if c&bit: s+=k*(f(st[:j]+(c^bit,)+st[j+1:])-Y)
                        if c in (1,2): s+=l*(f(st[:j]+(3,)+st[j+1:])-Y)
                    if st[-1]&2: s+=l*((c0+f(st+(1,)))/r-(c0+Y))
                    worst=max(worst,s/(c0+Y))
        return worst
res=[path_check(1,1,l,3,1) for l in(.5,2,8)]+[path_check(1,1,20,3,2),path_check(2,1,6,3,2),path_check(1,.5,6,4,2)]
print('V supermartingale, largest drift/V:',['%.1e'%x for x in res]);assert all(x<1e-9 for x in res)
# Lemma 9: n eigenvalues near -(a+k), gap to the rest; local bias from every start for small lambda
for name in('C5','star5','path5','pend'):
    n,nb=graph(name);D=max(map(len,nb));a,k=1.,.7;l=min(a,k)/(50*D);L=gen(n,nb,a,k,l);rho=a+k
    ev=sorted(np.linalg.eigvals(L).real)[::-1];assert abs(ev[0])<1e-9 and all(abs(e+rho)<.36*rho for e in ev[1:n+1]) and ev[n+1]<-1.5*rho
    mu=stat(L);X=np.array([[x>>v&1 for v in range(n)] for x in range(1<<n)],float)
    for T in(1,3): w6=max(w6,(min(a,k)/rho/4*math.exp(-2*rho*T)/abs(expm(T*L)@X-mu@X).max(1)).max())
print('small lambda: bound/actual site bias, worst start %.3f'%w6);print('ALL OK')
