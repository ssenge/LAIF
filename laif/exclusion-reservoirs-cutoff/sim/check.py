# Checks the main inequalities of proofs/PROOFS.md on random small systems (n=3..5), full matrix exponentials.
import numpy as np, itertools as it
from scipy.linalg import expm
rng=np.random.default_rng(1); tol=1e-9
worst=dict(kappa=0,row=0,drift=0,sand=0,upper=0,IoverS=0,IoverCS=0,lower=9,neg=0,root=0,QI=0)
def system(n,t,h,E,xi):
    N=1<<n; G=np.zeros((N,N)); L=-np.diag(xi)
    for (a,b),e in E.items():
        L[a,b]+=e;L[b,a]+=e;L[a,a]-=e;L[b,b]-=e
        for s in range(N):
            if (s>>a&1)!=(s>>b&1): G[s,s^(1<<a)^(1<<b)]+=e; G[s,s]-=e
    for v in range(n):
        for s in range(N):
            r=xi[v]*(h[v] if not s>>v&1 else 1-h[v]); G[s,s^(1<<v)]+=r; G[s,s]-=r
    return np.maximum(expm(t*G),0), expm(t*L)@np.ones(n), L
for trial in range(150):
    n=int(rng.integers(3,6)) if trial%5==0 else int(rng.integers(3,5)); N=1<<n
    q=rng.choice([.1,.3,.8]); h=rng.choice([q/2,1-q/2],n) if trial%2 else rng.uniform(q/2,1-q/2,n)
    E={(a,b):np.exp(rng.normal()*2) for a,b in it.combinations(range(n),2) if b==a+1 or rng.random()<.5}
    xi=np.exp(rng.normal(size=n)*1.5)*(rng.random(n)<.5); xi[rng.integers(n)]+=.5
    t=np.exp(rng.normal()); bits=np.array([[s>>i&1 for i in range(n)] for s in range(N)],float)
    r=q/2; h1=(h-r/2)/(1-r); v0=q/4*(1-q/4); K=4.5/v0
    P,u,L=system(n,t,h,E,xi); S=u@u
    # X-process: joint law at rho=1/2, scores per y
    X,_,_=system(n,t,h1,E,xi); J=X/N; sc=(bits-.5)/.25   # d/drho_y log weight
    for R in it.chain.from_iterable(it.combinations(range(n),k) for k in range(n-1)):
        rest=[x for x in range(n) if x not in R]
        for z in it.product([0,1],repeat=len(R)):
            m=np.all(bits[:,list(R)]==z,1) if R else np.ones(N,bool)
            Q=J*m[None,:]; Q=Q/Q.sum(); pe=Q.sum(0); px=Q.sum(1)
            mean=pe@bits; eb=bits-mean; C=(eb*pe[:,None]).T@eb; xb=bits-px@bits
            A=xb.T@Q@eb/.25          # A[y,x]=cov(xi_y,eta_x|zeta)/v_y
            worst['neg']=max(worst['neg'],-(A[:,rest].min()))
            U=A.sum(0); drift=0
            for b in rest:
                row=sum(-C[a,b] for a in rest if a!=b); worst['row']=max(worst['row'],row/C[b,b]); drift-=U[b]**2
                for a in rest:
                    if a==b: continue
                    k3=xb.T@Q@(eb[:,a]*eb[:,b])/.25
                    den=4*A[:,a]*A[:,b]*(-C[a,b]); ok=den>1e-16
                    if ok.any(): worst['kappa']=max(worst['kappa'],(k3[ok]**2/den[ok]).max())
                    e=0
                    for val in (0,1):
                        mm=m&(bits[:,b]==val); QQ=J*mm; w=(pe*mm).sum(); QQ=QQ/QQ.sum()
                        xx=bits-QQ.sum(1)@bits; ee=bits[:,a]-QQ.sum(0)@bits[:,a]
                        e+=w*((xx.T@QQ@ee).sum()/.25)**2
                    drift+=e-U[a]**2
            worst['drift']=max(worst['drift'],drift/(K*(U[rest]**2).sum()))
    # true process at rho=1/2
    F=P.sum(0)/N; g=(sc.T@P/N)/F                  # g[y,eta]
    Is=[F@(np.array(d)@g)**2 for d in it.product([-1,1],repeat=n)]; I=F@g.sum(0)**2
    worst['IoverS']=max(worst['IoverS'],max(Is)/S*q); worst['IoverCS']=max(worst['IoverCS'],np.log(max(Is)/S)-(-K*np.log(r)-np.log(4.5*(1-r)**2)))
    # Hessian: F_yz/F, offdiagonal; Q=-D^2 log F
    H=np.einsum('sy,sz,se->yze',sc,sc,P/N)/F
    for y in range(n): H[y,y]=0
    Q=g.sum(0)**2-H.sum((0,1)); worst['QI']=max(worst['QI'],abs(F@Q-I)/I)
    for eta in range(N):
        k=bits.sum(1); # polynomial in t: sum_xi (1/2+t)^k (1/2-t)^(n-k) P
        pol=sum((np.poly1d([float(P[s,eta])])*np.poly1d([1,.5])**int(k[s])*np.poly1d([-1,.5])**int(n-k[s]) for s in range(N)),np.poly1d([0.]))
        co=pol.c[::-1]/pol.c[-1]; tau=-np.roots(co)   # reversed: roots = 1/t_j
        worst['root']=max(worst['root'],np.abs(tau.imag).max())
        if Q[eta]<=1:
            for s in range(N):
                lin=(bits[s]-.5)@g[:,eta]; worst['sand']=max(worst['sand'],abs(np.log(P[s,eta]/F[eta])-lin)/(2/3*Q[eta]+1e-13))
    for s in range(N):
        tv=.5*abs(P[s]-F).sum(); worst['upper']=max(worst['upper'],tv/(.5*np.sqrt(max(Is))+5/3*I))
    worst['lower']=min(worst['lower'],.5*abs(P[0]-P[-1]).sum()/(S/(1+S)))
print("all ratios must be <=1 (lower >=1, IoverCS<=0, neg/root/QI ~0; IoverS is q*I/S, informative)")
for k,v in worst.items(): print(k,v)
assert worst['kappa']<1+1e-5 and worst['row']<1+1e-7 and worst['drift']<1 and worst['sand']<1+1e-6 and worst['upper']<=1 and worst['lower']>=1-1e-9 and worst['IoverCS']<=0 and worst['neg']<1e-9
