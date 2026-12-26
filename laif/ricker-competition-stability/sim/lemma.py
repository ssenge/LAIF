# test of Lemma 4 (a-priori bounds) on true compact invariant sets: attractors with UNSTABLE fixed point, any r,s; and of the DeltaV inequalities
import numpy as np
rng=np.random.default_rng(8); n=0; w=[9.]*5; bad=0
for _ in range(400):
    r=rng.uniform(2,3.6); s=rng.uniform(.2,3.2); c=rng.uniform(.02,.95); a=np.exp(rng.uniform(-1.5,1.5)); b=c/a
    if r<=a*s or s<=b*r: continue
    p=(r-a*s)/(1-c); q=(s-b*r)/(1-c); u,v=np.log(p)+.1,np.log(q)-.2; T=[]
    for i in range(6000):
        x,y=np.exp(u),np.exp(v)
        if i>2000: T.append((u,v))
        u,v=u+r-x-a*y,v+s-y-b*x
    T=np.array(T); u,v=T.T; x,y=np.exp(u),np.exp(v)
    if np.ptp(x)<1e-3: continue
    n+=1; M,m,Y=x.max(),y.min(),y.max(); k=min(q,Y*np.exp((1-c)*(q-Y))); x1=min(p,1/(1-c)); lam=x1*np.exp((1-c)*(p-x1))
    w[0]=min(w[0],(v-np.log(k)-b*(u-np.log(M))).min()); w[1]=min(w[1],(np.log(lam)+a*(v-np.log(m))-u).min())
    w[2]=min(w[2],np.exp(s-1)-Y if s>1 else s-Y)
print('nontrivial attractors',n,'min slack: L-bound %.4g, E-bound %.4g, Y-bound %.4g'%tuple(w[:3]))
N=10**6; x=np.exp(rng.uniform(-6,3,N)); y=np.exp(rng.uniform(-6,3,N)); r=rng.uniform(0,8,N); s=rng.uniform(0,2,N); a=np.exp(rng.uniform(-2,2,N)); b=np.exp(rng.uniform(-3,1,N))
X=r-x-a*y; W=s-y-b*x; P=np.expm1(X); Q=np.expm1(W); dV=b*x*x*P*P+2*a*b*x*y*P*Q+a*y*y*Q*Q-2*b*x*X*P-2*a*y*W*Q
D=(a*(2-s)*y>(r-2)*(b*x+2-s))&(r>2); S,T=x*(1+np.exp(X))/2,y*(1+np.exp(W))/2; O=(S<2)&(T<2)&((2-S)*(2-T)>a*b*S*T)
print('D points',D.sum(),'max dV',dV[D].max(),'| midpoint-region points',O.sum(),'max dV',dV[O].max())
