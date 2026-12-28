# Constants, the one-dimensional flux identity and the finite-view equation. One core, seconds. EP(law) = sum_j W_j [k|phi|^2 - 2 g_j Re phi + g_j^2 + 1 - k], k = 1-1/B, W_j ~ 2 w(t)dt
import numpy as np, itertools
def nodes(kind):
    if kind=='cont': t,c=np.polynomial.legendre.leggauss(60); t=4*(t+1); c=4*c      # [0,8] ~ infinity
    elif kind=='pm5': t=np.linspace(-5,5,17)[8:]; c=np.full(9,.625); c[0]/=2; c[-1]/=2
    else: t=np.linspace(0,3,17); c=np.full(17,3/16); c[0]/=2; c[-1]/=2
    return t,c*np.exp(-t*t/2),np.exp(-t*t/2)
def KH(x,N):
    t,w,g=N; s=np.sin(np.multiply.outer(x,t)); return s@(w*t),s@(w*t*g)
print('== constants: K*, H*, K*+H*, max r k(r), half period, min H on [0,half period]; per-direction versions scaled by sqrt(d)')
for kind in ['cont','pm5','0to3']:
    N=nodes(kind); hp=np.pi/(N[0][1]-N[0][0]) if kind!='cont' else 12.
    for d in [1,2,16,128]:
        if d==1: u=np.array([1.]); W=np.array([1.])
        else:
            a,W=np.polynomial.legendre.leggauss(100); a=(a+1)*np.pi/4; u=np.cos(a); W=W*np.sin(a)**(d-2); W/=W.sum()     # |u_1|
        r=np.linspace(0,hp*(1 if d==1 else min(3,d**.5)),600); K,H=KH(np.multiply.outer(r,u),N); k=(K*u)@W; h=(H*u)@W; s=d**.5
        print('%5s d=%3d  sqrt(d)*K* %.4f  sqrt(d)*H* %.4f  sum %.4f  max r k %.4f  half period %.2f  min h %.1e'%(kind,d,s*k.max(),s*h.max(),s*(k.max()+h.max()),(r*k).max(),hp,h.min()))
N=nodes('cont'); t,w,g=N
print('closed forms sqrt(pi/2e) %.4f  half %.4f ; 4C %.4f  4Cbar %.4f'%((np.pi/2/np.e)**.5,(np.pi/2/np.e)**.5/2,4*(w*t*t*(1-g)).sum(),4*(w*t*t*(1+g)).sum()))
z=np.linspace(.05,2,2000); f=KH(2*z,N)[0]-2*KH(z,N)[1]; print('two-cluster example: max K(2z)-2H(z) = %.4f at z=%.3f'%(f.max(),z[f.argmax()]))
print('== 1D minimizer, p = N(0,1): eta p f\' against Phi(s) = -4 E[(H(f)-K*mu(f)); X>x], and the scaling identity')
n=300; x=np.linspace(-5,5,n); hx=x[1]-x[0]; p=np.exp(-x*x/2); p/=p.sum(); pm=(p[1:]+p[:-1])/2
def J(f,eta):
    e=np.exp(1j*np.outer(f,t)); ph=p@e; D=np.diff(f)/hx; r=ph-g
    v=eta/2*(pm*D*D).sum()+2*(w*abs(r)**2).sum()
    G=p*(4*((1j*t*e)*(w*np.conj(r))).sum(1).real); G[1:]+=eta*pm*D/hx; G[:-1]-=eta*pm*D/hx; return v,G
for eta in [.1,1.,2.5]:
    A=np.zeros((n,n)); k=np.arange(n-1); c=eta*pm/hx**2; A[k,k]+=c; A[k+1,k+1]+=c; A[k,k+1]-=c; A[k+1,k]-=c
    S=np.linalg.inv(A+np.diag(4*p)); f=.8*x                       # implicit step: the tails have tiny weight, L-BFGS stalls there
    for it in range(6000):
        v,G=J(f,eta); f=f-S@G
        if abs(G/p).max()<1e-9: break
    e=np.exp(1j*np.outer(f,t)); Psi=4*((1j*t*e)*(w*np.conj(p@e-g))).sum(1).real; F=np.cumsum(p)[:-1]
    Phi=np.cumsum(p*Psi)[:-1]; flux=eta*pm*np.diff(f)/hx**2; en=(pm*(np.diff(f)/hx)**2).sum()
    print('eta %.1f steps %d residual %.0e loss %.4f (constant %.4f) max eta p f\' %.4f  max |flux-Phi| %.1e  max of flux/(4K*F(1-F)) %.3f ; eta E f\'^2 %.6f  -E f Psi %.6f'%(eta,it,abs(G/p).max(),v,2*(w*(1-g)**2).sum(),flux.max(),abs(flux-Phi).max(),(flux/(4*.76017*F*(1-F))).max(),eta*en,-(p*f*Psi).sum()))
print('== finite views: exact enumeration of the per-view loss, B=2, V=2,3, three inputs a,b,c with one shared view')
def loss(f,lam,dl,V,B,mult):
    N3=nodes('pm5'); t,w,g=N3; imgs=[[(0,1-dl),(1,dl)],[(2,1-dl),(1,dl)]]; inv=0
    for im in imgs:
        for c in itertools.product(im,repeat=V):
            z=np.array([f[a] for a,_ in c]); inv+=.5*np.prod([q for _,q in c])*((z-z.mean())**2).mean()
    P=[(1-dl)/2,dl,(1-dl)/2]; S=0
    for c in itertools.product(range(3),repeat=B):
        S+=np.prod([P[i] for i in c])*2*(w*abs(np.exp(1j*np.outer(np.array(f)[list(c)],t)).mean(0)-g)**2).sum()
    return (1-lam)*inv+lam*(B if mult else 1)*S
from scipy.optimize import brentq
N3=nodes('pm5')
for V,B,lam,mult in [(2,2,.05,0),(3,2,.05,0),(3,3,.02,1)]:
    z=.38; kap=1-1/B; rat=lam*(B if mult else 1)/(1-lam)
    force=lambda dl:4*(kap*((1-dl)/2*KH(np.array([2*z]),N3)[0][0]+dl*KH(np.array([z]),N3)[0][0])-KH(np.array([z]),N3)[1][0])
    dl=brentq(lambda dl:dl*z*2*(V-1)/V-rat*force(dl),0,.9); f=np.array([-z,0,z]); h=1e-5
    gr=[(loss(f+h*e,lam,dl,V,B,mult)-loss(f-h*e,lam,dl,V,B,mult))/2/h for e in np.eye(3)]
    Ks,Hs=.7602,.3801
    print('V %d B %d lam %.2f times B %d: overlap %.4f gradient %s  |f-Pf| %.5f  bound %.5f'%(V,B,lam,mult,dl,np.array2string(np.array(gr),precision=1),dl*z,rat*2*V/(V-1)*(kap*Ks+Hs)))
