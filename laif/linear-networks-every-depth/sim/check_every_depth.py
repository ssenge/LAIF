"""Numeric checks of formulas in PROOF.md: gradient, cyclic trace inequality, sharpness example, (1), (2), decay rates.
Run: python check_every_depth.py (one core, about a minute)."""
import numpy as np
rng=np.random.default_rng(0)
def prod(W):
    P=np.eye(W[0].shape[0])
    for w in W: P=w@P
    return P
def grad(W,M):
    E=prod(W)-M; n=len(M); G=[]
    for i in range(len(W)):
        A=prod(W[i+1:]) if i+1<len(W) else np.eye(n); B=prod(W[:i]) if i else np.eye(n)
        G.append(A.T@E@B.T)
    return G
loss=lambda W,M:.5*np.sum((prod(W)-M)**2); norm=lambda G:np.sqrt(sum(np.sum(g*g) for g in G))
# gradient against finite differences
for N,n in((3,2),(5,3)):
    W=[rng.normal(size=(n,n)) for _ in range(N)];M=rng.normal(size=(n,n));G=grad(W,M);V=[rng.normal(size=(n,n)) for _ in W];e=1e-5
    d=(loss([w+e*v for w,v in zip(W,V)],M)-loss([w-e*v for w,v in zip(W,V)],M))/(2*e)
    assert abs(d-sum(np.sum(g*v) for g,v in zip(G,V)))<1e-5*(1+abs(d))
# cyclic trace inequality
worst=9
for _ in range(20000):
    m=rng.integers(1,4);k=rng.integers(2,7);A=[rng.normal(size=(m,m))*rng.lognormal() for _ in range(k)]
    P=abs(np.trace(prod(A)));g=0
    for i in range(k):
        X=np.eye(m)
        for j in range(1,k): X=A[(i+j)%k]@X
        g+=np.sum(X*X)
    worst=min(worst,np.sqrt(g)/(P/m)**(1-1/k))
assert worst>=1-1e-9
# sharpness example
for n,N,k in((1,3,3),(2,5,4),(3,6,5)):
    T=np.diag(rng.uniform(.5,2,n))
    for s in(.3,.05):
        W=[-s*np.eye(n)]+[s*np.eye(n)]*(k-1)+[np.eye(n)]*(N-k)
        assert np.isclose(loss(W,T)-.5*np.sum(T*T),s**k*np.trace(T)+n/2*s**(2*k),atol=1e-13)
        assert np.isclose(norm(grad(W,T))**2,np.sum((T+s**k*np.eye(n))**2)*(k*s**(2*k-2)+(N-k)*s**(2*k)))
# (1) and (2): residual problem with X_i=O(eps): 0<=tr H<=C h^2, |g|/h ->0
def hess(X,T):
    N=len(X);m=len(T);x0=np.concatenate([x.ravel() for x in X]);D=len(x0);H=np.zeros((D,D))
    f=lambda x:np.concatenate([g.ravel() for g in grad([a.reshape(m,m) for a in x.reshape(N,-1)],T)])
    for i in range(D):
        v=np.zeros(D);v[i]=1e-6;H[:,i]=(f(x0+v)-f(x0-v))/2e-6
    return (H+H.T)/2,f(x0)
for m,N in((1,3),(2,3),(2,4)):
    T=np.diag(rng.uniform(.5,2,m)); X=[rng.normal(size=(m,m)) for _ in range(N)]; q=[]
    for eps in(.2,.1,.05):
        H,g=hess([eps*x for x in X],T);h=np.linalg.norm(H);t=np.trace(H);assert t>=-1e-7;q.append((t/h**2,np.linalg.norm(g)/h))
    assert q[0][1]>1.5*q[1][1]>2.2*q[2][1]*.99; print('m,N',m,N,'trH/h^2, |g|/h:',np.round(q,3).tolist())
# rates on the balanced ray n=1,N=3: e~t^-3, distance~1/t
x=np.array([-.5,.5,.5]);t=0.;dt=2e-3;out=[]
F=lambda x:-np.array([(x.prod()-1)*x[1]*x[2],(x.prod()-1)*x[0]*x[2],(x.prod()-1)*x[0]*x[1]])
for i in range(1000001):
    if i in(100000,1000000): out.append((t,.5*(x.prod()-1)**2-.5,np.linalg.norm(x)))
    a=F(x);b=F(x+dt/2*a);c=F(x+dt/2*b);d=F(x+dt*c);x=x+dt/6*(a+2*b+2*c+d);x=np.array([-1,1,1])*abs(x).mean();t+=dt
r=np.log(out[1][0]/out[0][0]);pe=-np.log(out[1][1]/out[0][1])/r;pd=-np.log(out[1][2]/out[0][2])/r
print('rates e, dist',pe,pd);assert abs(pe-3)<.05 and abs(pd-1)<.02
print('cyclic worst ratio',worst,'ALL OK')
