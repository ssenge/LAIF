"""Sanity checks for uniqueness.md: (a) sign count and the integral formula at S=2,3, (b) T<=0, (c) lemma 1 algebra."""
import numpy as np, itertools
from scipy.stats import norm
from scipy.special import xlogy
rng=np.random.default_rng(1)
# (a1) S=2: Monte Carlo P(full support, det<0) against formula (8), k=2
K=1.3;S=2;N=4_000_000
G=rng.normal(size=(N,2,2))/np.sqrt(S);M=np.eye(2)-K*G
det=M[:,0,0]*M[:,1,1]-M[:,0,1]*M[:,1,0]
x1=(M[:,1,1]-M[:,0,1])/det;x2=(M[:,0,0]-M[:,1,0])/det
hit=(x1>0)&(x2>0)&(det<0);mc=hit.mean();se=(mc/N)**.5
R=np.sqrt(S)/K
u=(np.arange(4000)+.5)*12/4000;th=(np.arange(1000)+.5)*np.pi/2/1000
U,T=np.meshgrid(u,th);m=(np.cos(T)+np.sin(T))/np.sqrt(2);s=K/np.sqrt(S)
Em=s*norm.pdf(m/s)-m*norm.cdf(-m/s)
f=np.sqrt(2)*R/(2*np.pi)*np.exp(-.5*((R*np.cos(T)-U)**2+(R*np.sin(T)-U)**2))*Em
form=f.sum()*(12/4000)*(np.pi/2/1000)
print("S=2 k=2 MC",mc,"+-",se,"formula",form);assert abs(mc-form)<4*se+1e-5
# (a2) enumeration: N=1+2N_- unless the homogeneous problem is bad
for K,S in((1.0,8),(1.3,8),(1.3,12)):
    n1=odd=0;tr=60 if S==12 else 300;neg=0
    for _ in range(tr):
        G=rng.normal(size=(S,S))/np.sqrt(S);sg=[]
        for k in range(1,S+1):
            for A in itertools.combinations(range(S),k):
                A=list(A);M=np.eye(k)-K*G[np.ix_(A,A)];x=np.linalg.solve(M,np.ones(k))
                if (x>0).all():
                    B=[i for i in range(S) if i not in A]
                    if (1+K*G[np.ix_(B,A)]@x<=0).all(): sg.append(np.sign(np.linalg.det(M)))
        n1+=len(sg)==1;odd+=sum(sg)==1;neg+=sg.count(-1)
    print("K,S",K,S,"P(N=1)",n1/tr,"P(degree 1)",odd/tr,"mean N_-",neg/tr)
# (b) T(u,alpha)
from scipy.optimize import brentq
for K in(.3,.8,1.,1.2,1.35,1.40):
    F=lambda u:(1+u*u)*norm.cdf(u)+u*norm.pdf(u)-1/K**2
    us=brentq(F,0,20);a=np.linspace(0,1,401)[:,None];u=np.linspace(0,us+6,601)[None]
    b=K*K*a;D=np.where(b>1,xlogy(b,b)-b+1,0)/(2*K*K);best=np.full((401,601),np.inf)
    H=-xlogy(a,a)-xlogy(1-a,1-a)
    for t in np.linspace(-.5,.25,151):
        c=1-2*t;L=-.5*np.log(c)-u*u/2*(1-1/c)+norm.logcdf(u/np.sqrt(c))
        best=np.minimum(best,H+(1-a)*norm.logcdf(-u)+a*L-t/K**2+D)
    i,j=np.unravel_index(best.argmax(),best.shape)
    print("K",K,"max T",best.max(),"at",u[0,j],a[i,0],"predicted",us,norm.cdf(us),"beta*",K*K*norm.cdf(us));assert best.max()<1e-9
# (c) smallest singular value of C-tG for t sqrt(nu)<1, against the limiting Gordon bound
S=500;n=300;t=1.0/np.sqrt(n/S)*.8;G=rng.normal(size=(n,n))/np.sqrt(S);C=np.eye(n);C[-1,-1]=.5
w=np.linspace(0,1,201)[:,None];c=np.linspace(0,1,201)[None];tau=.8
q=np.sqrt(w**2+.25*(1-w**2)+tau**2-2*tau*w*c)-tau*w*np.sqrt(1-c**2)
s=np.linalg.svd(C-t*G,compute_uv=0)[-1];print("smin",s,"Gordon limit",q.min());assert s>q.min()-.05
