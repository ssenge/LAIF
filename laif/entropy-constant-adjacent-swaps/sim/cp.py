# Kelley cutting planes for the certificate LP: for fixed theta the problem is concave in (A,eta,g,p1,P)
import numpy as np,sys
sys.path.insert(0,sys.path[0]); from fc import *
def optimise(c,ys,th=0.,N=21,iters=14,good=None,target=None):
    m=c.m; t=c.t; s=c.s; ab=c.Va>1; yref=max(ys[len(ys)//2],1e-3); L=(.02 if ab else yref**2)*t
    u=np.linspace(-1,1,N); am=min(c.amax,((m-1)*max(ys))**.5); u=am*np.sign(u)*np.abs(u)**1.5; a,b=np.meshgrid(u,u); k=(a<=b)&(a+b>=-1e-12); a=a[k];b=b[k]; D=b-a; S=a*a+b*b; co=basis(D,S)
    sc=yref**np.array([0,1,1,2,2,2.])
    # variables: dA,deta,dg (scaled), p1, P(6 scaled), u ; objective u (units of L)
    g0=2*c.cs*t*(1-t)*m/(2*(t-c.lam)*(m-2)); Vm=np.clip(1+s*t*ys[len(ys)//2],c.Va,(c.Va+c.Vb)/2 if ab else c.Vb); A0=2/s*Vm**(2/s-1); e0=-(A0*s-2*c.k)-2*g0*ys[len(ys)//2]*(0 if ab else 1)
    sA=(1. if ab else yref*t*3); lb=np.array([-.45*A0/sA if ab else -3,-1.5 if ab else -6,0,-1.5]); ub=np.array([1.2*A0/sA if ab else 3,1.5 if ab else 6,4,1.5]); se=1. if ab else yref*t
    if th==0: lb[3]=ub[3]=0
    base=-(2/s-c.k); rows=[];rhs=[]
    x=np.array([0,0,1.,0.]); par=lambda x:(A0+sA*x[0],e0+se*x[1],g0*x[2],x[3])
    def addcuts(A,eta,g,p1):
        k0=c.k
        for i,(kk,L0,L1,C0,C1) in enumerate(branches(c,A,eta,g,float(th),p1)):
            c.k=kk; q,X,Y=c.inner(A,D,L0+L1*S,True); c.k=k0; w=(X+Y)/2; v=(X-Y)/2
            # f = A l + fixed + (coefficients of eta,g,p1)
            al=(m-1)/(m-2); a0,a1=sig(c,al)[i]; sg=a0+a1*w
            fix=-c.k*w*w-c.lm*v*v+c.ca*(v-D)**2+2*c.cs*th*sg*(w-1)-c.cs*th*th*sg*sg
            l=(X**s+Y**s)/2; cg=S*(w-1)-th*S*sg; ce=w-1
            R=np.column_stack([-sA*l,-se*ce,-g0*cg,sg,co/sc*L,np.zeros(len(S))])/L
            rows.append(R); rhs.append((A0*l+e0*ce+fix+base)/L)
    def rhscuts(A,g):
        V=np.clip((A*s/2)**(s/(2-s)),c.Va,c.Vb)   # cV(A)<=V^{2/s}-A V linear cut
        for y in ys:
            for e in c.erng(y):
                q=1 if ab else (yref/y)**2; tl=c.tail(1.,y,e)   # tail=tl*g^2 >= tl*(2 g gk - gk^2)
                R=np.zeros(11); R[0]=sA*V; R[2]=2*tl*g*g0; R[4:10]=-c.mom(y,e)/sc*L; R[10]=L/q
                rows.append(R[None]/L*q); rhs.append(np.array([(V**(2/s)-A0*V-c.s0+c.k-base+tl*g*g)/L*q]))
    addcuts(*par(x)); [rhscuts(A0*f,g0) for f in (.8,.9,.95,.98,1,1.02,1.05,1.1,1.25,1.5,2)]; [rhscuts(A0,g0*f) for f in (0,.5,2,3)]
    best=(-1e18,None)
    for it in range(iters):
        Au=np.vstack(rows); bu=np.concatenate(rhs); wt=1/np.maximum(1,np.abs(Au).max(1))
        r=linprog([0]*10+[-1],Au*wt[:,None],bu*wt,bounds=list(zip(lb,ub))+[(-1e5,1e5)]*6+[(None,1e4)],method='highs')
        if r.status!=0: return best[0],best[1],0
        xn=r.x[:4]; ubd=-r.fun
        if ubd<(good or 0)*.1: break      # cannot succeed for this theta
        A,eta,g,p1=par(xn); v,_=solve(c,ys,A,eta,g,N,None,None,float(th),p1)
        if v>best[0]: best=(v,(A,eta,g,float(th),p1)); x=xn
        if best[0]>.85*ubd or (good and best[0]>good): break
        # cuts at the LP point and between it and the best point
        addcuts(A,eta,g,p1); rhscuts(A,g); z=(xn+x)/2 if best[1] else xn; q=par(z); addcuts(*q); rhscuts(q[0],q[2])
    return max(best[0],-99.),best[1],ubd
if __name__=="__main__":
    import time
    m,n=map(int,sys.argv[1:3]); c=C(m,n)
    for tok in sys.argv[3].split(','):
        a,b,y,z=map(float,tok.split(':')); c.setV(a,b); ys=[y,(y+z)/2 if a>1 else (y*z)**.5,z]
        for th in (0.,.03,.06,.1,.2) if a>1 else (0.,):
            t0=time.time(); print(tok,'th',th,optimise(c,ys,th),'%.1fs'%(time.time()-t0),flush=True)
