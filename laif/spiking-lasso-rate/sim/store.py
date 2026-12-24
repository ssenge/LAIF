"""Bound on the store in the proof of Theorem 7: start states with large excitation, so that w_i > K0 happens (R also bounds the start potentials). w = v - Wq is linear in t between spikes."""
import numpy as np, math
def lasso(C,d):
    x=np.zeros(len(d))
    for _ in range(200000):
        x0=x.copy()
        for i in range(len(d)): x[i]=max(0,x[i]+d[i]-C[i]@x)
        if abs(x-x0).max()<1e-14: break
    return x
rng=np.random.default_rng(11); act=nsp=total=0; ratio=0; big=0
for r in range(300):
    m=int(rng.integers(2,6)); n=int(rng.integers(m,3*m+1)); A=rng.normal(size=(m,n))
    if r%2: A+=2*rng.normal(size=(m,1))*rng.choice([-1,1],n)
    A/=np.linalg.norm(A,axis=0)
    if r%3==0: A=np.hstack([A,-A]); n*=2
    s=rng.normal(size=m)*rng.choice([.5,2,6]); lam=float(rng.choice([.03,.3])); C=A.T@A; d=A.T@s-lam
    if d.max()<=0: continue
    total+=1
    x=lasso(C,d); X=x.sum(); K0=2+X+abs(d).max(); W=C-np.eye(n)
    q=rng.exponential(1,n)*rng.choice([10,100,1000]); w=-W@q; v=np.minimum(1-1e-9,-rng.random(n)*rng.choice([0,1,1],n)*abs(w).max())
    b=np.zeros(n); B=np.zeros(n); R=max(1,abs(v-W@q).max(),abs(v).max()); t=0.; P=x>1e-9; seen=0
    while t<12:
        G=W@q; h=min(.01,12-t); val=lambda u:v+d*u-G*(-math.expm1(-u)); hit=None
        pts=[h]+[math.log(G[i]/d[i]) for i in range(n) if d[i]*G[i]>0 and G[i]<0 and 0<math.log(G[i]/d[i])<h]
        for u in sorted(pts):
            if val(u).max()>=1: hit=u; break
        sp=[]
        if hit is None: u=h
        else:
            lo,hi=0.,hit
            for _ in range(55):
                c=(lo+hi)/2
                if val(c).max()>=1: hi=c
                else: lo=c
            u=hi; sp=np.where(val(u)>=1-1e-12)[0]
        w0=v-G; v=val(u); q=q*math.exp(-u); w1=v-W@q; t+=u
        assert abs(w1-w0-d*u).max()<1e-6*(1+abs(w0).max())
        for i in np.where(P)[0]:
            if w0[i]>K0 and w1[i]>K0: b[i]+=x[i]*u
            elif w0[i]<=K0 and w1[i]>K0: b[i]=x[i]*(w1[i]-K0)/(w1[i]-w0[i])*u
            elif w0[i]>K0: B[i]=max(B[i],b[i]+x[i]*(w0[i]-K0)/(w0[i]-w1[i])*u); b[i]=0
            else: b[i]=0
        B=np.maximum(B,b); seen+=bool((b>0).any()); R=max(R,abs(w1).max())
        for i in sp:
            v[i]-=1; q[i]+=1; b[i]-=min(b[i],1); nsp+=1
        w=v-W@q; R=max(R,abs(w).max()); b[w<=K0]=0
        assert (v>=-R-abs(d)-1e-6*R).all()
    bd=x*(np.log(1+R+abs(d))+2)+1; assert (B<=bd).all(),(r,B,bd)
    if seen: act+=1; ratio=max(ratio,(B/bd)[P].max()); big=max(big,B.max())
print('problems:',total,'with w_i > K0:',act,'spikes',nsp,'largest store %.2f'%big,'largest store/bound %.3f'%ratio)
