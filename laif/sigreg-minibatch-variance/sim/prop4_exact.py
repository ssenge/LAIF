"""Exact variance of the shape gradient S' (Prop 4) as integrals over the correlation r of two uniform directions, against direct simulation."""
import numpy as np, sys
rng=np.random.default_rng(1)
t=np.linspace(-5,5,17); w=np.full(17,t[1]-t[0]); w[[0,-1]]/=2; w=w*np.exp(-t**2/2); g=np.exp(-t**2/2)
tt=np.outer(t,t); W=np.outer(w,w); gg=np.outer(g,g); a2=t[:,None]**2; b2=t[None,:]**2
S=lambda x:(W*x).sum((-1,-2))
def parts(N,r):
    r=np.atleast_1d(np.asarray(r,float))[:,None,None]
    P=gg*(np.cosh(tt*r)-1); Q=gg*np.sinh(tt*r); Pc=tt*gg*np.sinh(tt*r); Qc=tt*gg*np.cosh(tt*r); Pcc=tt**2*gg*np.cosh(tt*r); Qcc=tt**2*Q
    A,B,X=2*(1-1/N),4/N,-4*(1-1/N)
    ss=A*S(a2*b2*(P*P+Q*Q))+B*S(gg*a2*b2/4*P)+X*S(gg*a2*b2/4*2*P)+4*(N-1)**2/N*S(a2*b2*gg/4*P)          # d/ds d/ds'
    sc=A*S(-a2*2*(P*Pc+Q*Qc))+B*S(-gg*a2/2*Pc)+X*S(-gg*a2/2*Pc)                                          # d/ds d/dc
    cc=A*S(2*(Pc**2+P*Pcc+Qc**2+Q*Qcc))+B*S(gg*Pcc)
    c=A*S(2*(P*Pc+Q*Qc))+B*S(gg*Pc)
    return ss,sc,cc,c
def exact(K,M,N):                                    # |Delta|_F = 1, tr Delta = 0
    x,v=np.polynomial.legendre.leggauss(400); th=np.pi*(x+1)/2; r=np.cos(th); p=v*np.sin(th)**(K-2); p/=p.sum(); E=lambda f:(p*f).sum()
    rho=2/(K*(K+2)); P2=(K*r*r-1)/(K-1); ss,sc,cc,c=parts(N,r)
    off=4*rho*E(ss*P2)+4*rho*E(r*sc)+E(cc*(1-r*r))/(K*(K-1))+rho*E(cc*P2)+E(r*c)/K
    s1,x1,k1,c1=[float(q[0]) for q in parts(N,1.)]; B1=(w*t**2*g**2).sum()
    return (rho*(4*s1+4*x1+k1)+c1/K+4*B1**2*rho)/M+(1-1/M)*off
def sim(K,M,N,ev,R,b=2000):
    out=[]
    for _ in range(R//b):
        z=rng.standard_normal((b,N,K)); a=rng.standard_normal((b,K,M)); a/=np.linalg.norm(a,axis=1,keepdims=True)
        x=z@a; y=(z*ev)@a; tx=x[...,None]*t; c,s=np.cos(tx),np.sin(tx)
        C=c.mean(1)-g; Sn=s.mean(1); dC=(-s*t*y[...,None]).mean(1); dS=(c*t*y[...,None]).mean(1)
        out.append((2*N*(w*(C*dC+Sn*dS)).sum(-1)).mean(1))
    o=np.concatenate(out); v=o.var(); se=((o-o.mean())**2).std()/len(o)**.5; return v,se,o.mean()/(o.std()/len(o)**.5)
D2=.5*(w*t**4*g**2).sum(); eta=float(np.pi*4/5**1.5-np.pi*2**.5/8+np.pi/4*2**-1.5); gam=float(S(tt**2*gg**2*(np.cosh(tt)-1))/4)
lead=lambda K,M,N:4*eta/(M*K)+32*N*gam/(M*K*(K+2))+32*D2**2*(K*K+N)/K**4
bad=0
for K,M,N,kind,R in [(2,1,1,'spread',200000),(3,2,2,'spike',200000),(4,3,8,'spread',60000),(4,3,8,'spike',60000),(8,1,32,'spike',20000),(8,64,16,'spread',4000),(16,32,64,'spike',2000)]:
    ev=np.where(np.arange(K)%2==0,1.,-1.) if kind=='spread' else np.r_[1.,np.full(K-1,-1/(K-1))]
    if kind=='spread' and K%2: ev[-1]=0
    ev-=ev.mean(); ev/=np.sqrt((ev**2).sum()); v,se,m=sim(K,M,N,ev,R,min(2000,R)); e=exact(K,M,N); q=(v-e)/se; bad=max(bad,abs(q),abs(m))
    print('K%3d M%3d N%3d %-6s exact %.5f sim %.5f (%.1f se, mean %.1f se) leading order %.5f'%(K,M,N,kind,e,v,q,m,lead(K,M,N)))
print('exact/leading:',{(K,M,N):round(exact(K,M,N)/lead(K,M,N),3) for K in (16,32,128,1024) for M in (1,256,10**6) for N in (64,4096)})
assert bad<4
