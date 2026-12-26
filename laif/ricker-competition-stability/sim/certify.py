# Hypothesis of Theorem 5 checked by cellwise monotone bounds (no sampling of suprema). Every bound is loosened by S=1e-9,
# far above double rounding here (|terms|<~1e4); this is float with slack, not a formal interval library.
import numpy as np, time
from criterion import thesis
S=1e-9
def cert(r,s,a,b,N=3000,itmax=80):
    c=a*b
    if not(r>2>s>0 and r>a*s and s>b*r and c<1): return False
    p=(r-a*s)/(1-c); q=(s-b*r)/(1-c); Y=np.exp(s-1)+S if s>1 else s
    k=(q if s<=1 else min(q,Y*np.exp((1-c)*(q-Y))))-S
    M=np.exp(r-1)*(1+S); m=0.
    x1=min(p,1/(1-c)); lam=x1*np.exp((1-c)*(p-x1))*(1+S)
    for it in range(itmax):
        e=np.unique(np.concatenate([[0.],np.exp(np.linspace(np.log(M)-60,np.log(M),N)),M*np.linspace(0,1,N+1)])); e[-1]=M
        x0,x1_=e[:-1],e[1:]                                   # cells [x0,x1_]
        yl=np.maximum(m,k*(x0/M)**b)-S; yl=np.maximum(yl,0)
        if m>0: yl=np.maximum(yl,m*(x0/lam)**(1/a)-S)         # admissible y on the cell is >= yl
        g=yl<=Y; x0,x1_,yl=x0[g],x1_[g],yl[g]
        if (a*(2-s)*yl>(r-2)*(b*x1_+2-s)+S).all(): return True
        M2=min(M,np.exp((np.log(x1_)+r-x0-a*yl).max()+S))
        y0=np.maximum(yl,s-b*x1_); h=y0<=Y; z=(y0*np.exp(s-y0-b*x1_))[h].min()
        if s>1: z=min(z,Y*np.exp(s-Y-b*M))
        m2=max(m,z-S)
        if M-M2<1e-7*M and m2-m<1e-9: return False
        M,m=M2,m2
    return False
if __name__=='__main__':
    for P in [(2.5,1,1.8,.25),(3,.8,2.5,.15),(4,.9,3.5,.12),(5,.5,8,.06),(8,1,7,.08),(3,1.5,1.5,.2),(5,1.4,3,.1),(2.2,1.9,.6,.2)]:
        r,s,a,b=P; c=a*b; p=(r-a*s)/(1-c); q=(s-b*r)/(1-c)
        print(P,'p %.3f q %.3f J %.3f b*e^(r-1)/s %.2f'%(p,q,c*p*q/((2-p)*(2-q)),b*np.exp(r-1)/s),'cert',cert(*P),'thesis',thesis(*P))
    rng=np.random.default_rng(11); t0=time.time(); R={}; neg=0
    while time.time()-t0<40:
        r=rng.uniform(2,6); s=rng.uniform(0,2); rho=rng.uniform(0,2.3); a=max(r-rho,1e-3)/s; c=rng.uniform(0,min(1,a*s/r)); b=c/a
        if s<=b*r or rho>=r: continue
        p=(r-a*s)/(1-c); q=(s-b*r)/(1-c); st=p<2 and q<2 and (2-p)*(2-q)>c*p*q
        if not st: neg+=1; assert not cert(r,s,a,b,N=300); continue
        d=R.setdefault('s<=1' if s<=1 else 's>1',[0,0,0,0]); C=cert(r,s,a,b,N=1200); T=thesis(r,s,a,b); d[0]+=1; d[1]+=C; d[2]+=T; d[3]+=T and not C
    for k in sorted(R): d=R[k]; print(k,'stable samples',d[0],'certified %.3f thesis %.3f thesis-only %d'%(d[1]/d[0],d[2]/d[0],d[3]))
    print('unstable samples, none certified:',neg)
