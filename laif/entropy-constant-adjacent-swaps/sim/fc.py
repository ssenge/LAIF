# float search for certificates of (4.1) in PROOF.md.  Certificate: A, eta, g, P=(p0,p2,p11,p4,p31,p22) with, for all |a|,|b|<=amax, D=a-b, S=a^2+b^2, x=ab,
#   min_{0<=H,H'<=hcap} A(H^s+H'^s)/2 - k w^2 - t v^2 + ca (v-D)^2 + (eta+g S)(w-1) >= p0+p2 S+p11 x+p4(S^2-2x^2)+p31 S x+p22 x^2
import math, numpy as np, sys, json
from scipy.optimize import linprog, minimize, brentq
def p_of(m,n): x=math.pi/(2*n); return math.sin((m-1)*x)/(math.sin((m-1)*x)-math.sin((m-3)*x))
class C:
    def __init__(s,m,n):
        s.m=m; s.n=n; t=s.t=1/(2*p_of(m,n)-1); s.s=1+t
        s.k=t*t-2*t*(1-t)/(m-2)+2*(1-t)**2/((m-2)*(m-3)); s.ka=t*t-2*t*(1-t)/(m-2); s.lam=(m*t-2)/(m-2)
        import maj; s.c1=maj.c1(m,n); s.setK(0.); s.Vmax=(m*(m-1))**t; s.setV(1,1.1)
    def setK(c,tau):
        import maj; c.tau=tau; c.k,c.ka,c.lam,c.lm,c.s0=maj.weights(c.m,c.t,c.c1,tau); c.cs=c.k-c.lam; c.ca=c.lm-c.ka
    def setV(c,Va,Vb):
        """class Va<=E H^s<=Vb: cap on one entry, cap on |phi_i|"""
        c.Va,c.Vb=Va,Vb; N=c.m*(c.m-1); s=c.s; m=c.m
        f=lambda h:(h**s+(N-1)*((N-h)/(N-1))**s)/N-Vb
        c.hcap=brentq(f,1,N) if f(N)>0 else N
        M=N/2; f=lambda h:(h**s+(M-1)*((M-h)/(M-1))**s)/M-Vb; c.wcap=brentq(f,1,M) if f(M)>0 else M
        f=lambda q:(2*q**s+(m-2)*((m-2*q)/(m-2))**s)/m-Vb; c.rc=brentq(f,1,m/2)*(1+1e-6) if f(m/2)>0 else m/2
        r=np.linspace(0,m/(m-2),4001)
        def low(a):   # x-y'=2ma/(m-1), x+y'=m-(m-2)r
            d=2*m*a/(m-1); S=m-(m-2)*r; k=S>=d
            return (((S[k]+d)/2)**s+(np.maximum(S[k]-d,0)/2)**s+(m-2)*r[k]**s).min()/m-Vb
        am=(m-1)/2*(1-1e-9); c.amax=brentq(low,0,am) if low(am)>0 else (m-1)/2
        c.amax*=1.0005
    def inner(c,A,D,ze,arg=False):
        D=np.abs(np.ravel(D)); ze=np.ravel(ze); s=c.s; t=c.t; lm=c.lm; al=A/2
        h=np.unique(np.concatenate([np.linspace(0,min(4,c.hcap),41),np.geomspace(4,max(c.hcap,4.1),14),[c.wcap]]))
        X,Y=[z.ravel() for z in np.meshgrid(h,h)]; k=(X>=Y)&(X+Y<=2*c.wcap+1e-9); X=X[k];Y=Y[k]; e_=np.linspace(0,1,41)*min(c.wcap,c.hcap-c.wcap); X=np.concatenate([X,c.wcap+e_]); Y=np.concatenate([Y,c.wcap-e_])
        F0=lambda x,y,d,z:al*(x**s+y**s)-c.k*(x+y)**2/4-lm*(x-y)**2/4+c.ca*((x-y)/2-d)**2+z*((x+y)/2-1)
        out=np.empty(len(D)); ax=np.empty(len(D)); ay=np.empty(len(D))
        for i in range(0,len(D),500):
            d=D[i:i+500]; z=ze[i:i+500]; f=F0(X,Y,d[:,None],z[:,None]); j=f.argmin(1); cur=f[np.arange(len(j)),j]
            x=np.maximum(X[j],1e-6); y=np.maximum(Y[j],1e-6); cur=np.minimum(cur,F0(x,y,d,z)); best=cur.copy(); cur=F0(x,y,d,z)
            for _ in range(40):
                gx=al*s*x**t-c.k*(x+y)/2-lm*(x-y)/2+c.ca*((x-y)/2-d)+z/2; gy=al*s*y**t-c.k*(x+y)/2+lm*(x-y)/2-c.ca*((x-y)/2-d)+z/2
                hx=al*s*t*x**(t-1)-c.k/2-lm/2+c.ca/2; hy=al*s*t*y**(t-1)-c.k/2-lm/2+c.ca/2; hh=-c.k/2+lm/2-c.ca/2
                det=hx*hy-hh*hh; ok=(det>1e-14)&(hx>0); dn=np.where(ok,det,1)
                sx=np.where(ok,-(hy*gx-hh*gy)/dn,-.3*gx*x); sy=np.where(ok,-(hx*gy-hh*gx)/dn,-.3*gy*y); st=np.ones_like(x)
                for _ in range(14):
                    nx=np.clip(x+st*sx,x/5,c.hcap); ny=np.clip(y+st*sy,y/5,c.hcap); q=np.minimum(1,2*c.wcap/(nx+ny)); nx=nx*q; ny=ny*q; fn=F0(nx,ny,d,z); w=fn>cur
                    if not w.any(): break
                    st=np.where(w,st/4,st)
                g=fn<=cur; x=np.where(g,nx,x); y=np.where(g,ny,y); cur=np.where(g,fn,cur)
            out[i:i+500]=np.minimum(best,cur); w=f[np.arange(len(j)),j]<cur; ax[i:i+500]=np.where(w,X[j],x); ay[i:i+500]=np.where(w,Y[j],y)
        return (out,ax,ay) if arg else out
    def cV(c,A):
        s=c.s; V=np.clip((A*s/2)**(s/(2-s)),c.Va,c.Vb); return V**(2/s)-A*V
    def erng(c,y): m=c.m; return y*y*((m*m+3)/(m*m-1) if m%2 else 1), y*y*(m*m-3*m+3)/(m-1)
    def mom(c,y,e): m=c.m; return np.array([1,2*y,-y/(m-1),2*e,-2*e/(m-1),(m*y*y-e)/(m-1)])
    def tail(c,g,y,e): m=c.m; return c.cs*(g/(2*c.cs))**2*(2*e+2*(m*y*y-e)/(m-1)-4*y*y)
def sig(c,al):
    m=c.m; up=(al*(m-4)/2,al/(m-1)) if 2*c.rc-2>m/2-2+1/(m-1) else (2*al*(c.rc-1),0*al)
    return ((-2*al,2*al/(m-1)),up)
def branches(c,A,eta,g,th,p1):
    """two ends of sigma=a0+a1 w: returns (k', L0, L1, C0, C1): -k' w^2 + (L0+L1 S) w + (C0+C1 S)"""
    m=c.m; al=(m-1)/(m-2) if isinstance(c.k,float) else c.al
    out=[]
    for a0,a1 in sig(c,al):
        out.append((c.k-2*c.cs*th*a1+c.cs*th*th*a1*a1, eta+2*c.cs*th*(a0-a1)-2*c.cs*th*th*a0*a1-p1*a1, g*(1-th*a1), -eta-2*c.cs*th*a0-c.cs*th*th*a0*a0-p1*a0, -g*(1+th*a0)))
        if isinstance(th,float) and th==0 and p1==0: break
    return out
def inner2(c,A,D,S,eta,g,th,p1):
    if th==0 and p1==0: return c.inner(A,D,eta+g*S)
    k0=c.k; G=None
    for k,L0,L1,C0,C1 in branches(c,A,eta,g,th,p1):
        c.k=k; q=c.inner(A,D,L0+L1*S)+(L0+L1*S)+C0+C1*S; c.k=k0; G=q if G is None else np.minimum(G,q)
    return G
def basis(D,S): x=(S-D*D)/2; return np.array([np.ones_like(S),S,x,S*S-2*x*x,S*x,x*x]).T
def solve(c,ys,A,eta,g,N=41,yref=None,Gf=None,th=0.,p1=0.):
    yref=yref or ys[len(ys)//2]; yref=max(yref,1e-3)
    u=np.linspace(-1,1,N); am=min(c.amax,((c.m-1)*max(ys))**.5); u=am*np.sign(u)*(np.abs(u)**1.7); a,b=np.meshgrid(u,u); k=(a<=b)&(a+b>=-1e-12); a=a[k];b=b[k]; D=b-a; S=a*a+b*b
    G=inner2(c,A,D,S,eta,g,th,p1) if Gf is None else np.array([Gf(d,q)+c.ca*d*d for d,q in zip(D,S)]); co=basis(D,S); sc=yref**np.array([0,1,1,2,2,2.]); L=yref**2*c.t; ab=c.Va>1
    if ab: L=.02*c.t
    # scale unknowns: P=L*q/sc
    base=-(2/c.s-c.k)   # constant at w=1
    rows=[];rhs=[]
    for y in ys:
        for e in c.erng(y):
            q=1 if ab else (yref/y)**2; rows.append(np.append(-c.mom(y,e)/sc*q,1)); rhs.append((c.cV(A)-c.s0+c.k-base-c.tail(g,y,e))/L*q)
    Au=np.vstack([np.hstack([co/sc,np.zeros((len(a),1))]),rows]); bu=np.concatenate([(G+base)/L,rhs])
    wt=1/np.maximum(1,np.abs(Au).max(1)); r=linprog([0]*6+[-1],Au*wt[:,None],bu*wt,bounds=[(-1e5,1e5)]*6+[(None,1e4)],method='highs')
    if r.status!=0: return -1e9,None
    P=L*r.x[:6]/sc; P[0]-=base; return -r.fun,P
def design(c,ys,start=None,ev=60,N=33,two=False):
    y=ys[len(ys)//2]; t=c.t; s=c.s
    if start is None:
        g0=2*c.cs*t*(1-t)*c.m/(2*(t-c.lam)*(c.m-2)); Vm=np.clip(1+s*t*y,c.Va,c.Vb); start=[2/s*Vm**(2/s-1),None,g0,.1 if two else 0.,0.]
        start[1]=-(start[0]*s-2*c.k)-2*g0*y+.35*y*t; 
    start=list(start)+[0.]*(5-len(start))
    if two and start[3]==0: start[3]=.1
    y=max(y,.2) if c.Va>1 else y
    A0,e0,g0,t0,q0=start; mk=lambda z:(A0*np.exp(z[0]*y*t),e0+z[1]*y*t,g0*np.exp(z[2]))+((abs(t0+z[3]),q0+z[4]*t) if two else (0.,0.))
    f=lambda z:-solve(c,ys,*mk(z)[:3],N,None,None,*mk(z)[3:])[0]
    st=[[0,0,0],[.5,0,0],[0,1.,0],[0,0,.3]]
    if two: st=[[0]*5,[.5,0,0,0,0],[0,1.,0,0,0],[0,0,.3,0,0],[0,0,0,.1,0],[0,0,0,0,.2]]
    r=minimize(f,st[0],method='Nelder-Mead',options=dict(maxfev=ev,xatol=1e-3,fatol=1e-3,initial_simplex=st)); return -r.fun,tuple(map(float,mk(r.x)))
if __name__=="__main__":
    m,n=map(int,sys.argv[1:3]); c=C(m,n); Va,Vb=map(float,sys.argv[3].split(',')); c.setV(Va,min(Vb,c.Vmax)); print('t',c.t,'hcap',c.hcap,'amax',c.amax,'Vmax',c.Vmax)
    for tok in sys.argv[4].split(','):
        l,u=map(float,tok.split(':')); print(tok,design(c,[l,(l*u)**.5,u],ev=int(sys.argv[5]) if len(sys.argv)>5 else 60),flush=True)
