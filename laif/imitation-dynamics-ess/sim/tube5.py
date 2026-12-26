# Certificate: n=5 circulant A (first row -1,10,20,-20,-10), f(u)=exp(u/5): a positively invariant tube around a closed curve away from the ESS.
# y_i=log(x_i/x_5), y'=F(y). Curve g(th) (trig polynomial, period T). Phase th'=1+k.xi, k=c g'/|g'|^2, xi=y-g(th):
#   xi' = A xi + d + R,  A=DF(g)-g' k^T, d=F(g)-g', |R|<=C2/2 |xi|^2.   V=xi^T M(th) xi, S=-(M'+A^T M+M A)
#   V' = -xi^T S xi + (k.xi) xi^T M' xi + 2 xi^T M (d+R).  Need V'<0 on V=r^2.
# Midpoint-radius arithmetic in doubles with inflated radii + Taylor jets of order KJ in th.
# Assumes numpy exp/cos/sin and eigvalsh are accurate to a few ulps (radii below are inflated by 1e-15 relative, eigenvalues by 1e-9).
import numpy as np
from scipy.integrate import solve_ivp
from cycles import sysm
r0=[-1,10,20,-20,-10];B=np.array([[r0[(j-i)%5] for j in range(5)] for i in range(5)]) # integers, b=B x/5
X,rhs,jac=sysm(B/5.,np.exp,np.exp)
U=1e-15
class I:  # midpoint-radius array
    def __init__(s,m,r=0.): s.m=np.asarray(m,float);s.r=np.broadcast_to(np.asarray(r,float),s.m.shape)
    def __add__(s,o): o=o if isinstance(o,I) else I(np.full_like(s.m,o));m=s.m+o.m;return I(m,(s.r+o.r)*(1+U)+U*abs(m)+1e-300)
    __radd__=__add__
    def __neg__(s): return I(-s.m,s.r)
    def __sub__(s,o): return s+(-o)
    def __mul__(s,o):
        o=o if isinstance(o,I) else I(np.full_like(s.m,o));m=s.m*o.m
        return I(m,(abs(s.m)*o.r+s.r*abs(o.m)+s.r*o.r)*(1+4*U)+U*abs(m)+1e-300)
    __rmul__=__mul__
    def inv(s): a=abs(s.m);assert (a>2*s.r).all();return I(1/s.m,s.r/(a*(a-s.r))*(1+8*U)+U/a)
    def exp(s): e=np.exp(s.m);return I(e,e*np.expm1(s.r)*(1+8*U)+2*U*e)
KJ=6
class J:  # Taylor jet
    def __init__(s,c): s.c=c
    def __add__(s,o): return J([a+b for a,b in zip(s.c,o.c)]) if isinstance(o,J) else J([s.c[0]+o]+s.c[1:])
    __radd__=__add__
    def __neg__(s): return J([-a for a in s.c])
    def __sub__(s,o): return s+(-o)
    def __mul__(s,o):
        if not isinstance(o,J): return J([a*o for a in s.c])
        return J([sum((s.c[i]*o.c[k-i] for i in range(1,k+1)),s.c[0]*o.c[k]) for k in range(KJ+1)])
    __rmul__=__mul__
    def inv(s):
        w=[s.c[0].inv()]
        for k in range(1,KJ+1): w.append(-(sum((s.c[i]*w[k-i] for i in range(2,k+1)),s.c[1]*w[k-1])*w[0]))
        return J(w)
    def exp(s):
        w=[s.c[0].exp()]
        for k in range(1,KJ+1): w.append(sum((s.c[i]*w[k-i]*float(i) for i in range(2,k+1)),s.c[1]*w[k-1])*I(np.full_like(w[0].m,1./k),U/k))
        return J(w)
def trig(co,si,om,th,rad,der=0):
    # jet of sum co_k cos(k om th)+si_k sin(k om th), der-th derivative (0 or 1); th array, cell radius rad
    out=[]
    for j in range(der,KJ+1+der):
        m=0*th;R=0*th;fac=1.
        for i in range(1,j+1-der): fac*=i
        for k in range(len(co)):
            a=(k*om)**j/fac*(1.0)
            ph=k*om*th+j*np.pi/2;t1=co[k]*a*np.cos(ph);t2=si[k]*a*np.sin(ph);m=m+t1+t2
            L=abs(a)*np.hypot(co[k],si[k]);R=R+L*np.minimum(k*om*rad*1.0001,2)+L*(3e-15*(1+k*om*th.max()+j))
        out.append(I(m,R*(1+1e-12)))
    return J(out)
# trig with der=1: j-th coefficient of g' is g^{(j+1)}/j!
def curve():
    y0=np.log(np.array([.10251913,.13580566,.40499087,.09516505])/.26151928);n=4
    q=solve_ivp(rhs,(0,200),y0,method='DOP853',rtol=1e-12,atol=1e-13);y0=q.y[:,-1]
    v0=rhs(0,y0);ev=lambda t,y:(y-y0)@v0
    ev.direction=1;ev.terminal=True
    w=solve_ivp(rhs,(0,2),y0,method='DOP853',rtol=1e-12,atol=1e-13);T=2+solve_ivp(rhs,(2,20),w.y[:,-1],method='DOP853',rtol=1e-12,atol=1e-13,events=ev).t[-1]-2
    return y0,T
def fit(vals,nh): # samples on uniform grid -> cos, sin coefficients
    c=np.fft.rfft(vals)/len(vals);a=2*c.real[:nh+1];a[0]/=2;b=-2*c.imag[:nh+1];b[0]=0;return a,b
y0,T=curve();om=2*np.pi/T;NS=512;ts=np.arange(NS)*T/NS;NH=60
Y=solve_ivp(rhs,(0,T),y0,method='DOP853',rtol=1e-13,atol=1e-14,t_eval=ts).y
G=[fit(Y[i],NH) for i in range(4)]
print('T',T,'last harmonics',[float(np.hypot(a[-3:],b[-3:]).max()) for a,b in G])
ck=1.
def ev(ab,t,der=0):
    k=np.arange(len(ab[0]))*om;return (ab[0]*np.cos(k*t)+ab[1]*np.sin(k*t)).sum() if der==0 else (k*(-ab[0]*np.sin(k*t)+ab[1]*np.cos(k*t))).sum()
def Ac(t):
    y=np.array([ev(g,t) for g in G]);d=np.array([ev(g,t,1) for g in G]);return jac(0,y)-ck*np.outer(d,d)/(d@d)
def back(s,m):  # M(-s)
    A=Ac(-s);m=m.reshape(4,4);return (A.T@m+m@A+np.eye(4)).ravel()
q=solve_ivp(back,(0,13*T),np.eye(4).ravel(),method='DOP853',rtol=1e-9,atol=1e-10,t_eval=12*T+np.arange(NS//2)*T/(NS//2))
Ms=q.y.reshape(4,4,-1)[:,:,np.r_[0,np.arange(NS//2-1,0,-1)]]
MF=[[fit((Ms[i,j]+Ms[j,i])/2,50) for j in range(4)] for i in range(4)]
def everything(th,rad):
    g=[trig(*G[i],om,th,rad) for i in range(4)];dg=[trig(*G[i],om,th,rad,1) for i in range(4)]
    M=[[None]*4 for _ in range(4)];dM=[[None]*4 for _ in range(4)]
    for i in range(4):
        for j in range(i,4): M[i][j]=M[j][i]=trig(*MF[i][j],om,th,rad);dM[i][j]=dM[j][i]=trig(*MF[i][j],om,th,rad,1)
    e=[a.exp() for a in g];Z=(e[0]+e[1]+e[2]+e[3]+1.).inv();x=[a*Z for a in e]+[Z]
    fifth=I(np.full_like(th,.2),1e-16)
    b=[sum((x[j]*float(B[i,j]) for j in range(1,5)),x[0]*float(B[i,0]))*fifth for i in range(5)];E=[a.exp() for a in b]
    d=[E[i]-E[4]-dg[i] for i in range(4)]
    Db=[[x[j]*((-b[i])+fifth*float(B[i,j])) for j in range(4)] for i in range(5)]
    DF=[[E[i]*Db[i][j]-E[4]*Db[4][j] for j in range(4)] for i in range(4)]
    s2=(dg[0]*dg[0]+dg[1]*dg[1]+dg[2]*dg[2]+dg[3]*dg[3]).inv();k=[a*s2*ck for a in dg]
    A=[[DF[i][j]-dg[i]*k[j] for j in range(4)] for i in range(4)]
    MA=[[sum((M[i][l]*A[l][j] for l in range(1,4)),M[i][0]*A[0][j]) for j in range(4)] for i in range(4)]
    S=[[-(dM[i][j]+MA[i][j]+MA[j][i]) for j in range(4)] for i in range(4)]
    return g,d,M,dM,S,k,E
def enclose(P,C,rad): # Taylor enclosure: value over the cell
    m=P.c[0].m;R=P.c[0].r+sum((abs(P.c[i].m)+P.c[i].r)*rad**i for i in range(1,KJ))+(abs(C.c[KJ].m)+C.c[KJ].r)*rad**KJ
    return m,R*(1+1e-12)
def certify(NC=8000):
    rad=T/NC/2*(1+1e-9);th=(np.arange(NC)+.5)*T/NC
    P=everything(th,0.);C=everything(th,rad)
    def vec(p,c): return [enclose(a,b,rad) for a,b in zip(p,c)]
    nrm=lambda L:np.sqrt(sum((abs(m)+r)**2 for m,r in L)).max()*(1+1e-12)
    mat=lambda p,c:[[enclose(p[i][j],c[i][j],rad) for j in range(4)] for i in range(4)]
    def eig(L): m=np.array([[L[i][j][0] for j in range(4)] for i in range(4)]).transpose(2,0,1);R=np.sqrt(sum(L[i][j][1]**2 for i in range(4) for j in range(4)));w=np.linalg.eigvalsh(m);return (w[:,0]-R).min()-1e-9,(abs(w).max(1)+R).max()+1e-9
    d=nrm(vec(P[1],C[1]));gm=vec(P[0],C[0]);dist=np.sqrt(sum(np.maximum(abs(m)-r,0)**2 for m,r in gm)).min()
    m1,m2=eig(mat(P[2],C[2]));_,m3=eig(mat(P[3],C[3]));lam,_=eig(mat(P[4],C[4]));k=nrm(vec(P[5],C[5]))
    Em=max((m+r).max() for m,r in vec(P[6],C[6]))
    print(f'defect<={d:.3e} dist(curve,ESS)>={dist:.4f} M in [{m1:.4f},{m2:.3f}] |M\'|<={m3:.2f} S>={lam:.4f} |k|<={k:.3f} max f<={Em:.3f}')
    best=None
    for rho in 10.**np.arange(-8,-1,.05):   # rho = r/sqrt(m1) bounds |xi| in the tube
        r=rho*np.sqrt(m1);lo=r/np.sqrt(m2)
        C2=2*2*(16+8)*Em*np.exp(4*rho)      # |D^2F(xi,xi)|<=C2|xi|^2: |Db xi|<=4|xi|, |D^2 b(xi,xi)|<=8|xi|^2, f=f'=f'' in b
        ok=lam-(k*m3+m2*C2)*rho-2*m2*d/lo    # -V'/|xi|^2 lower bound on V=r^2
        if ok>0: best=(best or [])+[(rho,ok)]
    print('admissible |xi| radii rho:',('%.2e .. %.2e'%(best[0][0],best[-1][0])) if best else None,'=> invariant tube' if best and best[-1][0]<dist else 'FAILED')
    return best
if __name__=='__main__': assert certify()
