"""Switch points in the burden M, forward run of the model, loops of burdens (period 2 enough, even loops: constants)."""
import numpy as np
from scipy.optimize import minimize
from scipy.special import lambertw
from two_year_pulses import solve,shares,N,years,G
def scan(P,p,q,r,Ms):
    prev=None
    for M in Ms:
        V,z,Y,c,_=solve(P,M,p,q,r,n=101); d,nn,E=N(P,M,p,q,r,c); S=shares(P,M,q,r,z)
        print("M %.3f V %.4f Y %.4f gain %.2f%%"%(M,V,Y,100*(V/Y-1)),"const",c.round(3),"D %.3f N %.4f"%(d,nn),"E",E.round(3),"pulse",z.round(3),"max share %.3f"%S[z>1e-6].max())
scan(1/3,(1,1),(1.4,1.6),(4.5,5.5),[1.4,1.8,2.])
def bis(f,a,b):
    for _ in range(14): c=(a+b)/2; a,b=(a,c) if f(c) else (c,b)
    return b
w=(1/3,(1,1),(1.4,1.6),(4.5,5.5)); at=lambda M:solve(w[0],M,*w[1:],n=101)
nd=lambda M,k:N(w[0],M,*w[1:],at(M)[3])[k]
def pw(M): V,z,Y,c,_=at(M); return V>Y+1e-7
sD,sN,sX=bis(lambda M:nd(M,0)<0,1.4,1.7),bis(lambda M:nd(M,1)<0,1.8,2.1),bis(pw,1.7,2.05)
V,z,Y,c,_=at(sX); print("switches in M: (D) %.4f exact %.4f (N) %.4f"%(sD,sX,sN),"at the exact switch V",V,"pulse",z,"const",c,"shares",shares(w[0],sX,*w[2:],z)); assert sD<sX<sN
# forward run: breeding age 2, gain lag 2, burden lag 1, shares read off the pulse of the pair in culling.md
P,M,p,q,r=.33,1.94,(2.55,2.61),(1.4,1.6),(4.66,5.67)
V,z,Y,c,_=solve(P,M,p,q,r); S=shares(P,M,q,r,z); b=[[z[0],z[2]],[z[1],z[3]]]; tot=0
W=lambda B,q: lambertw(q*B).real/q   # x e^{qx} = B
sh=np.array([[S[0],S[2]],[S[1],S[3]]])
for t in range(2,42):               # births are recomputed for one cycle at a time (the pulse may be unstable: prescribe shares by feedback)
    B1=sh[t%2,0]*b[t-2][0]*np.exp(r[0]+P*b[t-2][1]); B2=sh[t%2,1]*b[t-2][1]*np.exp(r[1]-M*b[t-1][0])
    new=[W(B1,q[0]),W(B2,q[1])]; assert np.allclose(new,b[t%2],atol=1e-7),(new,b[t%2]); b.append(b[t%2])
    tot+=p[0]*b[t%2][0]*(1-sh[t%2,0])+p[1]*b[t%2][1]*(1-sh[t%2,1])
print("model run",tot/40,"V",V); assert abs(tot/40-V)<1e-6
for a in ((P,M,p,q,r),(1.2,.6,(1,3),(1,1),(4,2))):   # Theorem 1(c) at the maximizers; second pair is the harmless one
    P,M,p,q,r=a; V,z,Y,c,_=solve(*a); S=shares(P,M,q,r,z); s1=p[0]*z[:2]*S[:2]; s2=p[1]*z[2:]*S[2:]
    D=np.r_[-M*s2[::-1],P*s1]; pp=np.repeat(p,2); qq=np.repeat(q,2); i=z>1e-6
    print("V %.5f Y %.5f"%(V,Y),z.round(4),"shares",S.round(4)); assert np.allclose(S[i],((1+D/pp)/(1+qq*z))[i],atol=1e-4)
# loops of n burdens, species i burdened by i+1: any births, any spread kernels against constants (n even) / two-year pulses (n odd)
rng=np.random.default_rng(3)
for t in range(16):
    n=int([1,2,3,4][t%4]); p=rng.uniform(.5,2,n);q=rng.uniform(.6,1.6,n);r=rng.uniform(1,4,n);m=rng.uniform(.3,2.5,n)
    def val(b,k):                   # b: n x L, k: n x L kernels
        L=b.shape[1]; I=(np.arange(L)[:,None]-np.arange(L)[None,:])%L
        return sum(G(p[i],q[i],r[i],b[i],-m[i]*k[i][I]@b[(i+1)%n]).mean() for i in range(n))
    sm=lambda v:(lambda e:e/e.sum(1,keepdims=True))(np.exp(v-v.max(1,keepdims=True)))
    opt=lambda f,d,k:max(-minimize(f,rng.normal(size=d)*1.3,method="L-BFGS-B").fun for _ in range(k))
    c=opt(lambda v:-val(v[:n].reshape(n,1)**2,np.ones((n,1))),n,12)
    two=opt(lambda v:-val(v.reshape(n,2)**2,np.tile([0.,1.],(n,1))),2*n,14) if n%2 else c
    L=4; fr=opt(lambda v:-val(v[:n*L].reshape(n,L)**2,sm(3*v[n*L:].reshape(n,L))),2*n*L,6)
    print(n,"const %.4f two-year %.4f free %.4f"%(c,max(two,c),fr)); assert fr<=max(two,c)+1e-5
