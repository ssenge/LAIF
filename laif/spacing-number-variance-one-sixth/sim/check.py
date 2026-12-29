"""Numerical tests of the lemmas in PROOF.md (Gauss-Legendre Nystroem, double precision)."""
import numpy as np
from math import comb, pi
from scipy.integrate import simpson
gx,gw=np.polynomial.legendre.leggauss(64)
def lam(t,sg):                      # eigenvalues of K(x-y)+sg*K(x+y) on (0,t)
    x=t*(gx+1)/2; w=np.sqrt(t*gw/2)
    return np.clip(np.linalg.eigvalsh(w[:,None]*(np.sinc(x[:,None]-x)+sg*np.sinc(x[:,None]+x))*w),0,1)
def pmf(l,n=65):
    p=np.zeros(n); p[0]=1
    for q in l:
        p[1:]=p[1:]*(1-q)+p[:-1]*q; p[0]*=1-q
    return p
def dists(s):                       # pmf of N_1(s), N_2(s), N_4(s)
    a,b=pmf(lam(s/2,1)),pmf(lam(s/2,-1))
    e=np.zeros(131); e[0]=a[0]
    for k in range(64): e[2*k+1]=b[k]-e[2*k]; e[2*k+2]=a[k+1]-e[2*k+1]
    return e, np.convolve(a,b), (pmf(lam(s,1))+pmf(lam(s,-1)))/2
def cums(m):                        # central moments (m2,m3,m4) -> k2,k3,k4 allowing mean m1
    m1,m2,m3,m4=m; c2=m2-m1**2; c3=m3-3*m1*m2+2*m1**3; c4=m4-4*m1*m3+6*m1**2*m2-3*m1**4
    return np.array([c2,c3,c4-3*c2**2])
if __name__=="__main__":
    h=.02; S=np.arange(0,18+h/2,h); P=[dists(max(s,1e-9)) for s in S]
    print("targets 1/6, 0, -1/60 =",1/6,0,-1/60)
    for i,b in enumerate((1,2,4)):
        assert all(abs(p[i]@np.arange(len(p[i]))-s)<1e-7 for p,s in zip(P,S))
        for L in (1,2,3,4,5,6,8,10):
            n=np.arange(len(P[0][i])); D=np.array([p[i]@abs(L-n)-abs(L-s) for p,s in zip(P,S)])
            m=[0]+[k*(k-1)/2*simpson((S-L)**(k-2)*D,x=S) for k in (2,3,4)]
            q=P[round(L/h)][i]; M=[q@(n-L)**k for k in (1,2,3,4)]
            ks,kn=cums(m),cums(M)
            print(f"beta={b} L={L:2d} v={ks[0]:.5f}  k2:{kn[0]-ks[0]:.5f} k3(sum):{kn[1]+ks[1]:+.5f} k4:{kn[2]-ks[2]:+.5f}"
                  + (f"  L*(V-v-1/6)={L*(kn[0]-ks[0]-1/6):+.5f}" if b==4 else ""))
    print("Lemma: Tr K_+^m - Tr K_-^m -> 1/2; h_pm*t small; V_+-V_-; 1/(8 pi^2)=",1/(8*pi**2))
    for t in (2.3,4.6,9.3,14.7):
        lp,lm=lam(t,1),lam(t,-1); d=1e-3; z=np.exp(.4j); out=[]
        for sg in (1,-1):
            f=lambda u:np.log(1+(z-1)*lam(u,sg)).sum()-.4j*lam(u,sg).sum()
            out.append(abs(f(t+d)-f(t-d))/(2*d)*t)
        print(t,[round((lp**m).sum()-(lm**m).sum(),4) for m in (1,2,3,5,8)],np.round(out,4),(lp*(1-lp)).sum()-(lm*(1-lm)).sum())
    from scipy.special import sici
    for s in (1.3,4,7):             # exact identity V_4(s)=V_1(2s)/4+S(2s)/4
        n=np.arange(131); V1=dists(2*s)[0]@(n-2*s)**2; n4=np.arange(65); V4=dists(s)[2]@(n4-s)**2
        print("identity V4:",V4-V1/4-sici(2*pi*s)[0]/(4*pi))
    print("E_1(0;s) series check:",dists(.2)[0][0]-(1-.2+pi**2*.2**3/36-pi**4*.2**5/1200))
