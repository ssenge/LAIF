# rigorous small-y lemma, y in [0,ymax], V in [1,V1], scaled variables D^2=y d, S=y S^.   usage: local2.py m n ymax V1 sec
# derivation: PROOF.md, Section 6.  floats only propose parameters; every inequality is checked in arb.
import sys,math,json,time,os,numpy as np
sys.path.insert(0,sys.path[0]); import fc,verify as ve; from flint import arb
from scipy.optimize import linprog,minimize
def ball(a,b): a,b=arb(a),arb(b); return (a+b)/2+(b-a)/2*arb(0,1)
class J:   # value, d/dd, d/dS, d2/dd2, d2/dS2 (enough for the two pure second derivatives)
    def __init__(s,*c): s.c=c
    def __add__(a,b):
        if not isinstance(b,J): return J(a.c[0]+b,*a.c[1:])
        return J(*[x+y for x,y in zip(a.c,b.c)])
    __radd__=__add__
    def __neg__(a): return J(*[-x for x in a.c])
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b):
        if not isinstance(b,J): return J(*[x*b for x in a.c])
        p,q=a.c,b.c; return J(p[0]*q[0],p[1]*q[0]+p[0]*q[1],p[2]*q[0]+p[0]*q[2],p[3]*q[0]+2*p[1]*q[1]+p[0]*q[3],p[4]*q[0]+2*p[2]*q[2]+p[0]*q[4])
    __rmul__=__mul__
import maj
def lm1(t,c,kp,y): T=kp*y; return kp*(-4*c+2*c*T+4*c*T*(t-4*c*T+2*c*T*T))        # (lm-t)/y for tau=kp*y
def s01(c,kp,y): T=kp*y; return 8*c*kp*kp+16*c*c*kp*kp*T*T                       # (s0-1)/y^2
def KP(m,n): return maj.kap(m) if maj.SHARP(m,n) else 0.
def trial(d,S,y,q,cn):   # Z, kappa, xi of the trial point z=yZ, v=sqrt(y xi), xi=d(1+y kappa)^2
    t,k,ca,l1=cn; al,e1,g=q; tau=t*(1-t); c=t*(1-t)*(2-t)/12
    Z=(2*al+e1+g*S-tau*d)*(-1/(2*(t-k))); ka=(t*al-l1-tau*Z+2*c*d)*(-1/ca); o=1+y*ka
    return Z,ka,d*(o*o)
def low(d,S,y,q,cn):   # lower bound of (f(p*)-base-(2/s) al y)/y^2, a polynomial
    t,k,ca,l1=cn; al,e1,g=q; tau=t*(1-t); c=t*(1-t)*(2-t)/12; u=1+al*y; Z,ka,x=trial(d,S,y,q,cn)
    return (2*al+e1+g*S)*Z+Z*Z*(t*u-k)-Z*Z*Z*(u*tau/3*y)+x*(t*al-l1)-Z*x*(u*tau)+x*x*(u*c)-x*x*Z*(u*c*(3-t)*y)+d*ka*ka*(ca*y)
def Phat(d,S,p): x=(S-d)*(arb(1)/2 if isinstance(p[0],arb) else .5); return p[0]+S*p[1]+x*p[2]+(S*S-2*(x*x))*p[3]+S*x*p[4]+x*x*p[5]
def cvh(al,y,s,u): nu=2/(2-s); return -al*al/(2-s)*u**(nu-2)     # second-order Taylor bound of (cV-(2/s-1)-(2/s)al y)/y^2, sign handled in rhs()
def propose(c,y,q0,N=81,fev=160):
    m,t,s=c.m,c.t,c.s; kp=KP(m,c.n); c.setK(kp*y); cn=(t,c.k,c.ca,lm1(t,c.c1,kp,y)); u=np.linspace(-1,1,N)*math.sqrt(m-1); a,b=np.meshgrid(u,u); w=(a<=b)&(a+b>=-1e-12)&(a*a+b*b<=1.02*m); a,b=a[w],b[w]; d=(b-a)**2; S=a*a+b*b
    e_=np.linspace(.05,1,40)*m; d=np.append(d,2*e_); S=np.append(S,e_*.97); x=(S-d)/2; co=np.column_stack([np.ones_like(S),S,x,S*S-2*x*x,S*x,x*x,np.zeros(len(S))])
    es=((m*m+3)/(m*m-1) if m%2 else 1,(m*m-3*m+3)/(m-1))
    def f(q,full=False):
        r=linprog([0]*6+[-1],np.vstack([co]+[np.append(-c.mom(1.,e),1) for e in es]),np.append(low(d,S,y,q,cn),[cvh(q[0],y,s,1+q[0]*y)-s01(c.c1,kp,y)-c.tail(q[2],1.,e) for e in es]),bounds=[(-1e4,1e4)]*7,method='highs')
        return (-r.fun/t,r.x[:6]) if full else (r.fun/t if r.status==0 else 1e3)
    if fev: q0=minimize(f,q0,method='Nelder-Mead',options=dict(maxfev=fev,initial_simplex=[np.array(q0)*(1+h*np.eye(3)[i]) if i<3 else np.array(q0) for i,h in ((3,0),(0,.1),(1,.1),(2,.1))])).x
    return q0,*f(q0,True)
def rhs(r,q,p,Y,em):
    m,s=r.m,r.s; al,_,g=q; u=al*Y; nu=2/(2-s); lo=1e9
    B=arb.min(arb(1),1+u); B2=arb.max(arb(1),1+u); cv=-(2/s-1)*nu*(nu-1)/2*al*al*arb.max(B**(nu-2),B2**(nu-2))-s01(r.c1,arb(KP(m,r.n)),Y)
    for e in (em,arb(m*m-3*m+3)/(m-1)):
        w=(arb(m)-e)/(m-1); lo=min(lo,ve.lo(cv+p[0]+2*p[1]-p[2]/(m-1)+2*p[3]*e-2*p[4]*e/(m-1)+p[5]*w-r.cs*(g/(2*r.cs))*(g/(2*r.cs))*(2*e+2*w-4)))
    return lo
def core(r,q,p,Y,hc,budget=20000):
    """f>=P for H,H' in [0,hc]: strong convexity mu and the trial point"""
    t,k,ca=r.t,r.k,r.ca; l1=lm1(t,r.c1,arb(KP(r.m,r.n)),Y); cn=(t,k,ca,l1); m=r.m; al,e1,g=q; u=1+al*Y; HC=arb(hc)**(t-1); mu=2*arb.min(t*u*HC-k,t*u*HC-r.lm+ca)
    if not mu>0: return False,'mu',0
    b2,b3,b4=-t*(1-t)/2,t*(1-t)*(2-t)/6,-t*(1-t)*(2-t)*(3-t)/24; I=ball(0,1); st=[(0.,2.*m,0.,1.*m)]; cnt=0
    ev=lambda d,S:low(d,S,Y,q,cn)-Phat(d,S,p); vert={}
    def node(d,S):
        if (d,S) not in vert: vert[d,S]=ve.lo(ev(arb(d),arb(S)))
        return vert[d,S]
    while st:
        d1,d2,s1,s2=st.pop(); cnt+=1
        if d1>2*s2 or (math.sqrt(max(2*s1-d2,0))+math.sqrt(d1))/2>math.sqrt(m-1)*(1+1e-9): continue
        db,sb=ball(d1,d2),ball(s1,s2); j=ev(J(db,arb(1),arb(0),arb(0),arb(0)),J(sb,arb(0),arb(1),arb(0),arb(0)))
        Z,ka,x=trial(db,sb,Y,q,cn); z=Y*Z; o=1+z; ok=o>arb(.5)
        if ok:
            iv=arb(1)/o; r2=Y*x*iv*iv; r2=arb.max(r2,arb(0)); ok=r2<arb(.5) and o*(1+r2.sqrt() if r2>0 else 1+arb(ve.hi(r2)).sqrt())<=arb(hc)   # trial point inside the box
        if ok:
            om=(1-abs(z)); R3=t*(1-t)*(2-t)/6/(om*om*om)*I; ot=o**t; x_=arb.max(x,arb(0)); XI=x_*iv*iv; rem=I/(1-r2); th=1+z*I
            pw=lambda a:a*Z*th**(a-1)             # ((1+z)^a-1)/y
            S2=ka*(2+Y*ka); S1=1+Y*S2            # xi=d S1, S1=1+y S2
            A_=al; B_=pw(t-2); X1=S2+S1*A_+S1*u*B_        # (S1 u (1+z)^(t-2) - 1)/y
            gz=Y*(2*al*t*Z-u*t*(1-t)*Z*Z+2*u*R3*Y*Z*Z*Z-t*(1-t)*db*X1)+2*u*ot*XI*(b4*r2+b4*r2*r2*rem)
            br0=t*al-l1-t*(1-t)*Z+b3*db; C_=pw(t-3); X2=S2+S1*A_+S1*u*C_
            br1=Y*(t*al*pw(t-1)+b3*db*X2)-t*(1-t)*Z*(th**(t-2)-1)+u*o**(t-1)*XI*b3*r2*rem
            gv=2*ball(arb(d1).sqrt(),arb(d2).sqrt())*(br1+Y*ka*(br0+br1)); loss=ve.hi((gz*gz+Y*gv*gv)/(2*mu))
            err=(max(0,ve.hi(j.c[3]))*(d2-d1)**2+max(0,ve.hi(j.c[4]))*(s2-s1)**2)/8*(1+1e-9)+loss
            mn=min(node(d,S) for d in (d1,d2) for S in (s1,s2))
            if mn>=err*(1+1e-12): continue
        if cnt>budget or d2-d1<1e-3: return False,('cell',d1,s1,(mn,err,loss) if ok else None),cnt
        if d2-d1>2*(s2-s1): x=(d1+d2)/2; st+=[(d1,x,s1,s2),(x,d2,s1,s2)]
        else: x=(s1+s2)/2; st+=[(d1,d2,s1,x),(d1,d2,x,s2)]
    return True,None,cnt
def far(r,q,p,Y,yb,hc,hcap,ND=8,NH=40):
    """f>=P when H lies in [hc,hcap], H' in [0,hcap] (the other case by symmetry D->-D); returns the smallest margin"""
    t,s,k,ca=r.t,r.s,r.k,r.ca; m=r.m; al,e1,g=q; Aa=2/s*(1+al*Y); hm=arb(hcap); xb=ball(-m/2,m/2); sb=ball(0,m)
    if hcap<=hc: return 1e9
    sup=max(0,ve.hi(p[0]+p[1]*sb+p[2]*xb+p[3]*(sb*sb-2*xb*xb)+p[4]*sb*xb+p[5]*xb*xb))*yb*yb
    ze=-(2-2*k)+(e1+g*sb)*Y; Dm=math.sqrt(2*m*yb)*(1+1e-12); best=1e9; fA,fA2,ft,fs=float(Aa.mid()),float(r.A2.mid()),float(t.mid()),float(s.mid())
    hI=min(hcap,.95*(fA*fs*ft/2/fA2)**(1/(1-ft))) if fA2>0 else hcap; HI=arb(hI); cx=Aa*s*t/2*HI**(t-1)-r.A2
    if not cx>0: return -1
    w=lambda x,th:Aa/2*x**s-r.A2/2*x*x+th*x; dw=lambda x,th:Aa*s/2*x**t-r.A2*x+th; one=Aa-r.A2-r.B2+ze
    for i in range(NH):
        h1=hc+(hcap-hc)*i/NH; h2=hc+(hcap-hc)*(i+1)/NH if i<NH-1 else hcap; hb=ball(h1,h2); h0=arb((h1+h2)/2); rad=ve.hi(arb(h2)-h0)
        for sg in (1,-1):
            for l in range(ND):
                E=[]
                for D in (arb(Dm)*l/ND,arb(Dm)*(l+1)/ND):
                    a1=ze/2-sg*ca*D; th=ze/2+sg*ca*D; T=th-r.B2*h0; fT=float(T.mid()); x0=1.
                    for _ in range(40): x0=min(hI,max(1e-6,((r.fA2_*x0-fT)*2/(fA*fs))**(1/ft) if r.fA2_*x0>fT else 1e-6))
                    X=arb(x0); mn=ve.lo(w(X,T)-dw(X,T)*dw(X,T)/(2*cx))      # convex part [0,hI]
                    if hI<hcap:
                        if not dw(HI,T)>=0: return -2
                        mn=min(mn,ve.lo(w(hm,T)))
                    E.append(ve.lo(w(h0,a1)+mn-one-abs(dw(hb,a1)-r.B2*hm*ball(0,1))*rad))
                best=min(best,min(E)+ve.lo(ca*(arb(Dm)*l/ND)*(arb(Dm)*l/ND)))
    return best-sup
def certify(c,r,ya,yb,q,val,p,hcap,em):
    Y=ball(ya,yb); r.setK(arb(KP(r.m,r.n))*Y); p=list(map(float,p)); p[0]-=.5*val*c.t; q=[arb(float(z)) for z in q]; P=[arb(z) for z in p]; R=rhs(r,q,P,Y,em)
    if not R>=0: return False,'rhs %.2g'%(R/c.t)
    fr=[]
    hmax=(c.t/c.k)**(1/(1-c.t)) if c.k>0 else 1e9; r.fA2_=float(r.A2.mid()); hc=None
    if hcap<.9*hmax: hc=hcap
    else:
        for x in (.6,.75,.85,.92):
            h=1+(hmax-1)*x; F=far(r,q,P,Y,yb,h,hcap); fr.append(F)
            if F>=0: hc=h; break
    if hc is None: return False,'far %.3g'%max(fr)
    ok,why,cnt=core(r,q,P,Y,hc)
    return ok,(why or dict(cells=cnt,hc=hc,rhs=R/c.t))
if __name__=="__main__":
    m,n=map(int,sys.argv[1:3]); ymax,V1,sec=map(float,sys.argv[3:6]); f=f'{sys.path[0]}/loc2_{m}_{n}.json'; t0=time.time()
    st=json.load(open(f)) if os.path.exists(f) else dict(V1=V1,done=[],y=0.,w=2e-5,q=[.15,-.3,.15]); assert st['V1']==V1
    c=fc.C(m,n); r=ve.R(m,n); c.setV(1,V1); hcap,_,_=r.caps(c,V1); em=ve.emin(m); q=st['q']
    first=True
    while time.time()-t0<sec and st['y']<ymax:
        ya=st['y']; yb=min(ymax,ya+st['w']); q2,val,p=propose(c,(ya+yb)/2,q,fev=160 if first else 60); first=False
        ok,info=certify(c,r,ya,yb,q2,val,p,hcap,em)
        if '-v' in sys.argv: print('%.3g %.3g val %.4f %s %s  %.0fs'%(ya,yb,val,ok,str(info)[:150],time.time()-t0))
        if ok: st['done'].append([ya,yb,list(map(float,q2)),val,list(map(float,p)),info]); st['y']=yb; st['q']=q=list(map(float,q2)); st['w']*=1.6
        else:
            st['w']/=2
            if st['w']<1e-7: print('stuck',info); break
        json.dump(st,open(f,'w'))
    print(m,n,'y reached',st['y'],'of',ymax,'cells',len(st['done']))
