"""Stage-structured Lotka-Volterra communities with random projection matrices (discrete time):
x_i(t+1) = exp((A N(t))_i) L_i(t) x_i(t), N_i = c_i . x_i.  Compares long-run means of N with the solution of the
complementarity problem N >= 0, w = -(gamma + A N) >= 0, N.w = 0, gamma_i = Lyapunov exponent of L_i alone."""
import itertools, numpy as np
rng=np.random.default_rng(3)
def lcp(g,A):
    n=len(g)
    for k in range(n+1):
        for S in itertools.combinations(range(n),k):
            S=list(S); N=np.zeros(n)
            if S: N[S]=np.linalg.solve(A[np.ix_(S,S)],-g[S])
            if (N>=-1e-12).all() and (g+A@N<=1e-12).all(): return N
T=60000; worst=0; ext=0
for trial in range(12):
    n,k=4,3
    B=rng.normal(size=(n,n)); A=(B-B.T)*.25-np.diag(rng.uniform(.3,.6,n))   # A + A^T negative definite
    base=rng.uniform(.1,.9,(n,k,k)); base*=np.exp(rng.uniform(-.15,.35,n))[:,None,None]/np.array([max(abs(np.linalg.eigvals(b))) for b in base])[:,None,None]
    c=rng.uniform(.2,1,(n,k)); amp=.5
    env=np.exp(amp*rng.uniform(-1,1,(T,n,k,k))+.15*np.sin(2*np.pi*np.arange(T)/12)[:,None,None,None])
    y=np.ones((n,k)); lg=np.zeros(n); u=np.ones((n,k))/k; lx=np.zeros(n)-1; mean=np.zeros(n)
    for t in range(T):
        N=np.exp(lx)*(c*u).sum(1); mean+=N
        u=np.einsum('ikl,il->ik',base*env[t],u); s=u.sum(1); u/=s[:,None]; ls=np.log(s); lg+=ls; lx+=ls+A@N
    g=lg/T; N=lcp(g,A); err=abs(mean/T-N).max(); worst=max(worst,err); ext+=(N==0).sum()
    w=g+A@N; assert err<1e-3 and abs(lx/T-w).max()<1e-3, (lx/T,w)
    print(trial,'gamma',g.round(3),'LCP',N.round(3),'sim',(mean/T).round(3))
print('largest difference',worst,'excluded species',ext)
