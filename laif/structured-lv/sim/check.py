"""Theorem 1 with delays, seasons, noise and class-selective harvest pulses, discrete time (step dt).
The run decides which species the complementarity problem must exclude; for surviving species the comparison of the
means tests that log N_i does not drift. Asserts: means, exclusion and growth rates of excluded species."""
import itertools, numpy as np
def lcp(g,A):
    n=len(g)
    for k in range(n+1):
        for S in itertools.combinations(range(n),k):
            S=list(S); N=np.zeros(n)
            if S: N[S]=np.linalg.solve(A[np.ix_(S,S)],-g[S])
            if (N>=-1e-12).all() and (g+A@N<=1e-12).all(): return N
rng=np.random.default_rng(5); T=80000; dt=.1; n,k=4,3; worst=0
for trial in range(8):
    C=rng.uniform(.5,2,n); B=rng.normal(size=(n,n)); A=np.diag(1/C)@((B-B.T)*.4-np.diag(rng.uniform(.3,.6,n)))
    lag=rng.integers(0,8 if trial<4 else 60,(n,n)); np.fill_diagonal(lag,0); h=lag.max()+1
    base=rng.uniform(.0,.5,(n,k,k)); r=rng.uniform(-.3,.8,n)
    c=rng.uniform(.2,1,(n,k)); u=np.ones((n,k)); lx=np.full(n,-1.); hist=np.zeros((h,n)); lg=np.zeros(n); M=np.zeros(n); mx=0
    amp=rng.uniform(.2,1.,n); ph=rng.uniform(0,6,n)
    for t in range(T):
        N=np.exp(lx)*(c*u).sum(1); hist[t%h]=N; M+=N; mx=max(mx,N.max())
        NL=hist[(t-lag)%h,np.arange(n)] if t>=h else np.tile(N,(n,1))
        G=base*np.exp(.5*rng.uniform(-1,1,(n,k,k)))
        v=u+dt*(np.einsum('ikl,il->ik',G,u)+(r+amp*np.sin(2*np.pi*t*dt/10+ph)-.7)[:,None]*u)
        if t%100==0: v=v*np.array([.5,.9,1.])          # class-selective harvest pulse
        s=v.sum(1); u=v/s[:,None]; lg+=np.log(s); lx+=np.log(s)+dt*(A*NL).sum(1)
    g=lg/(T*dt); x=lcp(g,A); e=abs(M/T-x).max(); worst=max(worst,e)
    print(trial,'maxN %.1f'%mx,'x',x.round(3),'mean',(M/T).round(3),'err %.4f'%e)
    tol=.005 if trial<4 else .01  # long delays: log densities swing by about 70, so the error at time T is about 70/T
    w=g+A@x; assert mx<1e3 and e<tol and abs(lx/(T*dt)-w).max()<tol, (e,lx/(T*dt),w)
print('worst',worst)
