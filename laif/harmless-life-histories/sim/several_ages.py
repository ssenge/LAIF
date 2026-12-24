"""Species that breed at several ages (several-ages.md): small pulses with odd periods for Theorem 4 (b) with burdens at lag 1 only, the examples of
Theorems 4 and 5, the storage inequality of Theorem 5 at random points, the window of Theorem 4 (c), and the bound of Theorem 1 for one species with burdens.
Numerical checks, not proofs."""
import numpy as np
from scipy.optimize import minimize, minimize_scalar, brentq
rng=np.random.default_rng(1)
# --- 1. Interior of a linear piece, ages 1,2 with phi=(.5,.5): the circulant is singular at period 2.
# kill before 1: price 1; survivors to the end: 0. (L): alpha=kappa=1. burden m at lag 1.
q,m,r=1.,1.5,2.; phi=np.array([.5,.5])
f=lambda x:-x*(1-np.exp((q+m)*x-r)); x=minimize_scalar(f,bounds=(0,r/(q+m)),method='bounded',options=dict(xatol=1e-13)).x; Y=-f(x)
for N in (5,7,11,13):
    w=np.pi*(1-1/N); t=np.arange(N); best=-9
    for eps in (.01,.03,.1,.2):
        b=x*(1+eps*np.cos(w*t)); s=b*np.exp(q*b+m*np.roll(b,1)-r)
        A=np.zeros((N,N))
        for i in t:
            for a in (1,2): A[i,(i-a)%N]+=phi[a-1]
        th=np.linalg.solve(A,s)/b
        # forward verification from the shares alone
        bb=list(b[-2:])
        for k in range(3*N):
            j=k%N; sup=sum(phi[a-1]*bb[-a]*th[(j-a)%N] for a in (1,2))
            z=brentq(lambda z:z*np.exp(q*z+m*bb[-1]-r)-sup,0,20,xtol=1e-14); bb.append(z)
            if k<N: assert abs(z-b[j])<1e-8
        ok=th.min()>0 and th.max()<1; gain=np.mean(b*(1-th))/Y-1
        if ok: best=max(best,gain)
    sym=abs(1+x*(q+m*np.exp(-1j*w)))
    print('interior phi=.5,.5 N',N,'symbol',round(sym,4),'best rel gain',best)
    if sym<1: assert best>0
# --- 2. once-breeder, age 1, same q,m,r: period two
b=lambda e:x*np.array([1+e,1-e]); 
for e in (.1,.3,.5,.8):
    B=b(e); s=B*np.exp(q*B+m*B[::-1]-r); print('once-breeder e',e,'yield',np.mean(B-s),'const',Y,'max share',max(s/B[::-1]))
def P2(z): B=np.exp(z); s=B*np.exp(q*B+m*B[::-1]-r); return -np.mean(B-s)+100*np.sum(np.maximum(0,s-B[::-1]))
R=min((minimize(P2,rng.normal(-1,1,2),method='Nelder-Mead',options=dict(xatol=1e-10,fatol=1e-13,maxiter=5000)) for _ in range(20)),key=lambda R:R.fun); print('once-breeder best period 2 (penalized search)',-R.fun,np.exp(R.x))
B=np.array([.285,.687]); s=B*np.exp(q*B+m*B[::-1]-r); S=s/B[::-1]; print('pulse of the page: shares',S,'yield',np.mean(B-s))
assert abs(Y-.26434)<1e-5 and S.max()<1 and np.allclose(S,[.2092,.9944],atol=1e-4) and abs(np.mean(B-s)-.2724)<1e-4
# --- 3. Kink: phi=(.6,.4), prices 1 (before and after breeding at 1), 0 after 2: kappa+=2.5
E=.6;kp=2.5; X=(r+np.log(E))/(q+m); beta=1/(q+m); bl=beta/(kp*E)
assert bl<X and E*np.exp(r)*(r/q)*np.exp(-m*r/q)>bl*np.exp(q*bl)
o=np.linspace(1e-3,1,100001); xs=(r+np.log(o))/(q+m); ys=np.where(o<E,1,1-kp*(o-E))*xs
assert ys.max()<=X+1e-9; print('kink: Y*',X,'b_low',bl,'margin',E*np.exp(r)*2*np.exp(-3),bl*np.exp(bl))
# storage inequality at random (b,o)
W=lambda b:beta*(np.log(b)+q*b)+beta*np.maximum(0,np.log(bl/b))
bb=np.concatenate([np.exp(rng.uniform(-12,np.log(2.0),200000)),rng.uniform(.2,2,200000)]); oo=np.exp(rng.uniform(-8,8,400000))
def inv(v):  # b exp(q b)=v
    from scipy.special import lambertw
    return lambertw(q*v).real/q
bn=inv(np.exp(r)*oo*bb*np.exp(-m*bb)); lhs=bb-kp*bb*np.maximum(0,oo-E)+W(bn)-W(bb)-X
print('storage inequality, largest left side minus right side',lhs.max()); assert lhs.max()<1e-9
# optimize true culls (S1,S2 per cohort), period n
def yld(p,n,cy=30):
    p=np.clip(p,-30,30); p[2*n:]=np.minimum(p[2*n:],2)
    S1=1/(1+np.exp(-p[:n]));S2=S1/(1+np.exp(-p[n:2*n])); b=[X,X]+[];tot=0
    b=list(np.exp(p[2*n:2*n+2]))
    for k in range(n*cy):
        s=E*b[-1]*S1[(k-1)%n]+(1-E)*b[-2]*S2[(k-2)%n]
        b.append(inv(np.exp(r)*s*np.exp(-m*b[-1])))
    b=np.array(b[2:]);i=np.arange(len(b))%n
    # price 1 for all killed before or after breeding 1 = 1-S2
    return np.mean((b*(1-S2[i]))[-n*10:])
bst=0
for n in (2,3,4):
  for _ in range(4):
    R=minimize(lambda p:-yld(p,n),rng.normal(0,2,2*n+2),method='Nelder-Mead',options=dict(maxiter=500)); bst=max(bst,-R.fun)
print('best cull found in the example of Theorem 5',bst,'vs',X); assert bst<=X+1e-6
# --- 4. window theorem: random lag kernels, T=2, ages 2 and 3, gains too, strong burdens
worst=-9;cnt=0
q4,Pg,Mb,r4=1.,.3,2.5,2.;E=.6;km,kp=.3,2.;y=1.;c=Pg-Mb;X4=(r4+np.log(E))/(q4-c);be=y/(q4-c);lo,hi=be/(kp*E),be/(km*E)
assert lo<X4<hi
for _ in range(20000):
    n=rng.integers(2,8);b=np.clip(X4*np.exp(rng.uniform(0,.5)*rng.normal(size=n)),lo,hi)
    L=np.zeros(n);
    k=rng.dirichlet([.3]*2);l=rng.dirichlet([.3]*2)
    for a in (1,2):L+=Pg*k[a-1]*np.roll(b,a)-Mb*l[a-1]*np.roll(b,a)
    s=b*np.exp(q4*b-L-r4);bT=np.roll(b,2)
    v=np.mean(y*bT+np.where(s<E*bT,km*(E*bT-s),-kp*(s-E*bT)));worst=max(worst,v-X4*y);cnt+=1
print('window worst',worst,cnt);assert worst<=1e-12
z=(r4+np.log(E))/(q4-Pg);print('empty year classes',z/2,'const',X4);assert z/2>X4
# --- 5. two-year bound with alpha!=kappa: one species, relaxed value at random periodic births and lags
al,ka=1.,.7;q5,m5,r5=1.,2.,2.
Ph=lambda B:np.mean(al*B-ka*B*np.exp(q5*B+m5*B[::-1]-r5))
V=max(-minimize(lambda z:-Ph(np.abs(z)),rng.uniform(0,3,2),method='Nelder-Mead',options=dict(xatol=1e-9,fatol=1e-12)).fun for _ in range(30))
g=-9
for _ in range(60):
    n=rng.integers(3,9);l=np.array([1.,0,0,0,0,0]) if _%3==0 else rng.dirichlet([.3]*6)
    F=lambda z:-np.mean(al*np.abs(z)-ka*np.abs(z)*np.exp(q5*np.abs(z)+m5*sum(l[a-1]*np.roll(np.abs(z),a) for a in range(1,7))-r5))
    g=max(g,-minimize(F,np.where(np.arange(n)%2==0,1.4,.01)+rng.uniform(0,.3,n) if _%2==0 else rng.uniform(0,2,n)).fun)
print('V',V,'best periodic',g);assert g<=V+1e-7
# --- 6. the constant shares of Theorem 4 (c) can lead out of the window
q6,P6,M6,r6,E6=1.,.4,1.2,2.5,.6; X6=(r6+np.log(E6))/(q6-P6+M6); b=[X6*(1+(-1)**k*1e-3) for k in range(4)]
for t in range(4000): b.append(inv(np.exp(r6+P6*b[-2]-M6*b[-1])*E6*b[-2]))
print('constant',X6,'after a disturbance of 0.1 %: births',b[-2:],'yield',np.mean(b[-1000:])); assert abs(np.mean(b[-1000:])-1.6576)<1e-3 and abs(X6-1.1051)<1e-4
