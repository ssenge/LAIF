"""E[sum of A_t] for the pointed peeling chain, all degrees 2c, solved exactly (floating point) from small to large states.
PROOF.md: this is at most C M^(1/4), M = c m + p, from every state (p, m)."""
import numpy as np, sys
from scipy.special import gammaln as G
def run(c,Mmax):
    mm=Mmax//c; pp=Mmax
    p=np.arange(pp+1)[:,None]; m=np.arange(mm+1)[None,:]
    R=c/(c-1); lg=-np.log(c)-(c-1)*np.log(R)
    M=c*m+p; L=M-m
    with np.errstate(all='ignore'):
        lF=np.log(p/M)+G(M+1)-G(L+1)-G(m+1)+m*lg-p*np.log(R)
    F=np.exp(lF); F[0,:]=0; F[0,0]=1; F[~np.isfinite(F)]=0
    b=np.exp(G(2*p+1)-2*G(p+1)-2*p*np.log(2)); Z=b*F; W=Z/(L+1)
    psi=np.exp((c-1)*np.log(4)+2*G(c+1)-G(2*c+1)+np.log(2)) # 4^(c-1)/C(2c-1,c)
    V=np.zeros((pp+1,mm+1)); mass=0
    for S in range(1,Mmax+1):                                # increasing M
        for m0 in range(0,S//c+1):
            p0=S-c*m0
            if p0<1: continue
            z=Z[p0,m0]; v=0; tot=0
            if m0:
                q=psi*Z[p0+c-1,m0-1]/z*np.exp(lg)*R**(c-1)*1.0; tot+=q
                v+=q*(min(1,c/p0)+V[p0+c-1,m0-1])
            w=W[:p0,:m0+1]; z2=Z[p0-1::-1,m0::-1][:p0,:m0+1]; pr=2*w*z2/z/(4*R)
            tot+=pr.sum(); v2=V[p0-1::-1,m0::-1][:p0,:m0+1]
            A=np.minimum(1,(np.arange(p0)+2)/p0)[:,None]
            v+=(pr*(A+v2)).sum(); V[p0,m0]=v; mass=max(mass,abs(tot-1))
    out=[]
    for S in range(Mmax//4,Mmax+1,Mmax//4):
        out.append(max(V[S-c*k,k] for k in range(S//c+1) if S-c*k>=1)/S**.25)
    print("c=%d  mass error %.1e  max over p of E[sum A]/M^(1/4) at M=%s: %s"%(c,mass,[Mmax//4*i for i in (1,2,3,4)],np.round(out,3)))
for c,M in ((2,160),(5,240),(20,400)): run(c,M)
