"""Expected number of solutions with negative determinant, S = 4 and unequal rates: enumeration against formula (2) of
uniqueness-general.md, with the determinant and positivity factors by Monte Carlo."""
import numpy as np, itertools, math
from scipy.special import ndtr
rng=np.random.default_rng(1)
def ell(n,k,S,g):
    p=(math.sqrt(1+g)+math.sqrt(1-g))/2;q=(math.sqrt(1+g)-math.sqrt(1-g))/2
    X=rng.normal(size=(n,k,k))/math.sqrt(S);return p*X+q*X.transpose(0,2,1)
def direct(r,K,g,n):
    S=len(r);G=ell(n,S,S,g);N=np.zeros(n);Nm=np.zeros(n);by={}
    for k in range(1,S+1):
        for A in map(list,itertools.combinations(range(S),k)):
            if not r[A].any(): continue
            B=[i for i in range(S) if i not in A]
            M=np.eye(k)-K*G[:,A][:,:,A]
            x=np.linalg.solve(M,np.broadcast_to(r[A][:,None],(n,k,1)))[...,0]
            ok=(x>0).all(1)
            if B: ok&=((r[B]+K*np.einsum('nij,nj->ni',G[:,B][:,:,A],x))<=0).all(1)
            neg=ok&(np.linalg.det(M)<0);N+=ok;Nm+=neg;by[tuple(A)]=neg.mean()
    return N,Nm,by
def formula(r,K,g,n=4000):
    S=len(r);out={}
    sg=np.linspace(0,9,181);sg=(sg[1:]+sg[:-1])/2;ph=np.linspace(0,math.pi/2,61);ph=(ph[1:]+ph[:-1])/2
    s,f=np.meshgrid(sg,ph,indexing='ij');a=s*np.cos(f);t=s*np.sin(f);w=s*(sg[1]-sg[0])*(ph[1]-ph[0])
    for k in range(2,S+1):
        M=np.eye(k-1)-K*ell(n,k-1,S,g);d=np.linalg.det(M);inv=np.linalg.inv(M)
        Z=d*inv[:,0,0];V=d*np.einsum('ni,ni->n',rng.normal(size=(n,k-1))/math.sqrt(S),inv[:,:,0])
        Psi=np.array([np.maximum(-(aa*d-g*tt*tt*Z-tt*K*math.sqrt(1-g*g)*V),0).mean() for aa,tt in zip(a.ravel(),t.ravel())]).reshape(a.shape)
        sig=2*math.pi**((k-1)/2)/math.gamma((k-1)/2)
        fk=sig*(1+g)**-.5*(S/(2*math.pi*K*K))**(k/2)*t**(k-2)*s**-k*np.exp(-S/(2*K*K)*((1-a)**2/(1+g)+t*t))*Psi
        for A in map(list,itertools.combinations(range(S),k)):
            b=r[A];
            if not b.any(): continue
            nb=np.linalg.norm(b);bh=b/nb;u=s/(K*nb/math.sqrt(S))
            z=rng.normal(size=(n,k));z-=np.outer(z@bh,bh);z/=np.linalg.norm(z,axis=1)[:,None]
            Pi=np.array([((c*bh+q*z)>0).all(1).mean() for c,q in zip(np.cos(ph),np.sin(ph))])
            o=np.ones_like(u)
            for i in set(range(S))-set(A): o=o*ndtr(-r[i]*u)
            out[tuple(A)]=(fk*o*Pi[None]*w).sum()
    return out
for r,K,g in [((0,.3,1,2.),1.0,.3),((0,0,.05,2.),2.5,-.5),((.5,.5,1,3.),1.0,0.)]:
    r=np.array(r);N,Nm,by=direct(r,K,g,400000);fo=formula(r,K,g)
    print(r,K,g,'EN- direct %.5f +- %.5f formula %.5f'%(Nm.mean(),Nm.std()/632,sum(fo.values())),'P(N!=1) %.4f P(N=1+2N-) %.4f'%((N!=1).mean(),(N==1+2*Nm).mean()))
    print('  ',[(A,round(by[A],5),round(float(v),5)) for A,v in fo.items()])
