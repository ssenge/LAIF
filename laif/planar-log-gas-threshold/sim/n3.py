"""n=3: first symmetric eigenvalue on S^3 with density |u^3-v^3|^a (Rayleigh-Ritz, floating point, upper bounds).
Prints s from s(s+2+3a)=lambda per phase sector m; centre of mass optimal iff all s>=1."""
import numpy as np, sys
from scipy.linalg import eigh
def grid(nx=160,npsi=96):
    x,w=np.polynomial.legendre.leggauss(nx); x=(x+1)/2; w=w/2      # x=cos^2 chi uniform
    # refine towards x=1/2 (collisions) by splitting with quadratic map
    t=x; xs=np.concatenate([.5-.5*t**2,.5+.5*t**2]); ws=np.concatenate([w*t,w*t])
    p=(np.polynomial.legendre.leggauss(npsi)[0]+1)/2; pw=np.polynomial.legendre.leggauss(npsi)[1]/2
    # psi period 2pi/3 enough by symmetry; collisions at psi=0
    ps=np.concatenate([np.pi/3*p**2,-np.pi/3*p**2]); pw=np.concatenate([2*p*pw,2*p*pw])/2
    X,P=np.meshgrid(xs,ps,indexing='ij'); W=np.outer(ws,pw)
    return np.sqrt(X)*np.exp(1j*P/2),np.sqrt(1-X)*np.exp(-1j*P/2),W
def run(a,m,deg):
    u,v,W=grid(); V=u**3-v**3; W=(W*abs(V)**a).ravel(); W/=W.sum()
    s=(np.sqrt(a*a+16)-a)/2; L=[]
    def mono(p,q,k): # u^p v^q with negative = conj, times |u|^2k
        return (max(p,0),max(q,0),max(-p,0)+0,max(-q,0),k)
    for (al,be),mv,D in [((0,0),0,deg),((s/2+1,s/2-1),6,deg-2),((s/2-1,s/2+1),-6,deg-2)]:
        mm=m-mv
        for p in range(-D-8,D+9):
            q=mm-p
            if (p-q)%3 or q>p and False: continue
            for k in range(0,D):
                if abs(p)+abs(q)+2*k<=max(D,abs(mm)): L.append((mono(p,q,k),al,be))
    F=[];G=[]
    lu=(3*u**2/V,-3*v**2/V)
    for (a1,b1,c1,d1,k),al,be in L:
        def f(u,v,sw):
            g=u**a1*v**b1*np.conj(u)**c1*np.conj(v)**d1*abs(u)**(2*k)
            return g,g*((a1+k)/u),g*(b1/v),g*((c1+k)/np.conj(u)),g*(d1/np.conj(v))
        g1=f(u,v,0); h=f(v,u,1); g2=(h[0],h[2],h[1],h[4],h[3])
        g=[x+y for x,y in zip(g1,g2)]
        R=abs(V)**(al+be)*np.exp(1j*(al-be)*np.angle(V))
        f0=g[0]*R; d=[(g[1]+g[0]*al*lu[0])*R,(g[2]+g[0]*al*lu[1])*R,(g[3]+g[0]*be*np.conj(lu[0]))*R,(g[4]+g[0]*be*np.conj(lu[1]))*R]
        rad=u*d[0]+v*d[1]+np.conj(u)*d[2]+np.conj(v)*d[3]
        F.append(f0.ravel()); G.append((np.array(d).reshape(4,-1),rad.ravel()))
    F=np.array(F);r=np.array([x[1] for x in G]);D4=np.array([x[0] for x in G])
    M=(F.conj()*W)@F.T; E=sum(2*(D4[:,i].conj()*W)@D4[:,i].T for i in range(4))-(r.conj()*W)@r.T
    sc=1/np.sqrt(np.diag(M).real); M=M*np.outer(sc,sc);E=E*np.outer(sc,sc)
    w,U=np.linalg.eigh(M); keep=w>1e-10; T=U[:,keep]/np.sqrt(w[keep])
    e=np.linalg.eigvalsh(T.conj().T@E@T); e=e[e>1e-6] if m==0 else e
    B=2+3*a; return (-B+np.sqrt(B*B+4*e[0]))/2
if __name__=="__main__":
    for a in [2.0001,2.25,2.5,2.75,3,3.5,4,6,10]:
        print(a,[ (m,round(run(a,m,8),5)) for m in range(0,7)],flush=True)
    print('conv',[run(3.,m,d) for m in (2,3) for d in (6,8,10)])
    from scipy.optimize import brentq
    print('crossing s=1 in sector m=2:',[round(brentq(lambda a:run(a,2,d)-1,2.9,3.3),4) for d in (8,10,12)])
