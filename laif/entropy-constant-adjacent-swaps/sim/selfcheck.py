# independent float tests: (a) E M_{2t}(z)^2 <= <H,KH>, (b) the identity for Phi, (c) stored certificates against random arrays (pointwise and in expectation).
import sys,json,itertools,numpy as np; sys.path.insert(0,sys.path[0]); import math
def p_of(m,n): x=math.pi/(2*n); return math.sin((m-1)*x)/(math.sin((m-1)*x)-math.sin((m-3)*x))
import maj
rng=np.random.default_rng(5)
_C={}
def recheck1(m,n,it):
    import fc,verify as ve,mucert,rowcert; from flint import arb
    if (m,n) not in _C: _C[m,n]=(fc.C(m,n),ve.R(m,n),ve.emin(m))
    c,r,em=_C[m,n]; a,b,y,z=it['cell']; ct=it['cert']; c.setV(a,min(b,c.Vmax)); tau=maj.tau_of(m,n,a,y,z); c.setK(tau); r.setK(arb(tau)); ve.SM[0]=m*z
    assert (rowcert if ct.get('kind')=='row' else mucert).check(r,c,ct,a,b,y,z,em)[0]
def arrays(m,N):
    for _ in range(N):
        z=rng.integers(4); f=rng.normal(size=m); off=~np.eye(m,dtype=bool)
        if z==0: H=np.exp(rng.choice([.05,.3,1,2])*rng.normal(size=(m,m)))
        elif z==1: H=np.maximum(1+rng.choice([.03,.2,.5])*(f[:,None]-f[None,:])+rng.choice([0,.05])*rng.normal(size=(m,m)),0)
        elif z==2: H=(rng.random((m,m))<rng.choice([.1,.3,.7]))+rng.choice([0,.1,1])*rng.random((m,m))
        else: H=1+0*off; H=H*1.; i,j=rng.choice(m,2,False); H[i,j]+=rng.choice([.3,2,10,30]); H[j,i]+=rng.choice([0,1,10])
        H=np.where(off,H,0.); 
        if H.sum()>0: yield H/H.sum()*m*(m-1)
def test(m,n,N=400):
    t=1/(2*p_of(m,n)-1); s=1+t; off=~np.eye(m,dtype=bool); E=lambda X:X[off].mean(); q=list(itertools.permutations(range(m),4)); I,K,J,L=np.array(q).T
    al=(m-1)/(m-2); c1=maj.c1(m,n)
    def par(tau): k,ka,lam,lm,s0=maj.weights(m,t,c1,tau); return k,lm,s0,k-lam,lm-ka
    ce=json.load(open(f'{sys.path[0]}/ver_{m}_{n}.json')); mu=[]
    for f in ('mu','mus'):
        try: mu+=json.load(open(f'{sys.path[0]}/{f}_{m}_{n}.json'))['done']
        except OSError: pass
    lc=json.load(open(f'{sys.path[0]}/loc2_{m}_{n}.json')); used=[0,0,0]; sl=[9.,9.,9.]; mPhi=9
    for H in arrays(m,N):
        a,b,c,d=H[I,J],H[I,L],H[K,J],H[K,L]; F=(((a**(2*t)+b**(2*t)+c**(2*t)+d**(2*t))/4)**(1/t)).mean()
        sq,nb,op=(a*a+b*b+c*c+d*d).mean()/4,(a*b+c*d+a*c+b*d).mean()/4,(a*d+b*c).mean()/2
        w=(H+H.T)/2; v=(H-H.T)/2; R=H.sum(1)/(m-1); C=H.sum(0)/(m-1); W_=(R+C)/2-1; ph=(m-1)/m*(R-C)/2; D=ph[:,None]-ph[None,:]
        V=E(H**s); add=al*(W_[:,None]+W_[None,:]); y=(ph**2).mean(); S=ph[:,None]**2+ph[None,:]**2; x=ph[:,None]*ph[None,:]
        for tau in {0.,maj.tau_of(m,n,1,y,y),.3*(c1>0)}:       # majorant and identity
            k,lm,s0,cs,ca=par(tau); d_=t/2-2*c1*tau+c1*tau*tau; e_=(1-t)/2+2*c1*tau+c1*tau*tau; Q=4*d_*d_*sq+8*d_*e_*nb+4*e_*e_*op; assert F<=Q*(1+1e-10)
            Phi=V**(2/s)-Q; assert abs(Phi-(V**(2/s)-s0+k-k*E(w*w)-lm*E(v*v)+cs*E(add*add)+ca*E((v-D)**2)))<1e-9*Q
        mPhi=min(mPhi,V**(2/s)-F)
        def Pp(P): return P[0]+P[1]*S+P[2]*x+P[3]*(S*S-2*x*x)+P[4]*S*x+P[5]*x*x
        for it in ce:
            A0,B0,y1,y2=it['cell']
            if A0<=V<=B0 and y1<=y<=y2:
                k,lm,s0,cs,ca=par(maj.tau_of(m,n,A0,y1,y2)); A,eta,g,th,p1,_=it['par']; f=A*(H**s+H.T**s)/2-k*w*w-lm*v*v+ca*(v-D)**2+(eta+g*S)*(w-1)
                if th or p1: sg=add; f=f+cs*th*2*sg*(w-1)-cs*th*th*sg*sg-g*th*S*sg-p1*sg
                sl[0]=min(sl[0],(f-Pp(it['P']))[off].min()); used[0]+=1
        for it in mu:
            A0,B0,y1,y2=it['cell']; ct=it['cert']
            if not(A0<=V<=B0 and y1<=y<=y2): continue
            if ct.get('kind')!='theta' and 'Pv' not in ct: recheck1(m,n,it)      # recomputes the P (constant shifted) that was verified in arb
            if A0<=V<=B0 and y1<=y<=y2 and ct.get('kind')=='row':
                import rowcert; k,lm,s0,cs,ca=par(maj.tau_of(m,n,A0,y1,y2)); nd=np.array(ct['idx'])/rowcert.HN; Fw=np.interp(w,nd,ct['F']); K1=al*cs*(1-ct['rho'])
                f=ct['A']*(H**s+H.T**s)/2-k*w*w-lm*v*v+ca*(v-D)**2+ct['g2']*S*(w-1)-Fw; sl[1]=min(sl[1],(f-Pp(ct['Pv']))[off].min()); used[1]+=1
                rw=2*K1*W_**2+(Fw*off).sum(1)/(m-1)+ct['p1']*W_; assert rw.min()>=ct['r0v']-1e-12; g2=ct['g2']; e4=(ph**4).mean(); cV=min(vv**(2/s)-ct['A']*vv for vv in (A0,B0,np.clip((ct['A']*s/2)**(s/(2-s)),A0,B0)))
                tot=cV-s0+k+E(Pp(ct['Pv']))+ct['r0v']-2*e4*g2*g2/(4*al*cs*ct['rho']); Phi=V**(2/s)-s0+k-k*E(w*w)-lm*E(v*v)+cs*E(add*add)+ca*E((v-D)**2); assert tot<=Phi+1e-9,(tot,Phi)
            elif A0<=V<=B0 and y1<=y<=y2 and ct.get('kind')!='theta':
                k,lm,s0,cs,ca=par(maj.tau_of(m,n,A0,y1,y2)); KK=al*cs*(1-ct.get('rho',0.)); g2=ct.get('g2',0.)
                nd=np.linspace(-1,ct['rc']-1,len(ct['mu'])); M=np.interp(W_,nd,ct['mu']); p2=ph**2; g=ct['g']
                one=lambda Wi,Mi,qi:KK*Wi*Wi+Mi*(w-1-Wi)+ct['p1']*Wi+g*qi*(w-1-Wi)
                f=g2*S*(w-1)+ct['A']*(H**s+H.T**s)/2-k*w*w-lm*v*v+ca*(v-D)**2+one(W_[:,None],M[:,None],p2[:,None])+one(W_[None,:],M[None,:],p2[None,:])
                sl[1]=min(sl[1],(f-Pp(ct['Pv']))[off].min()); used[1]+=1
        for ya,yb,q3,val,p,_ in lc['done']:
            if V<=lc['V1'] and ya<=y<=yb and y>0:
                a_,e_,g=q3; k,lm,s0,cs,ca=par(maj.kap(m)*y if maj.SHARP(m,n) else 0.); p=list(p); p[0]-=.5*val*t; f=2/s*(1+a_*y)*(H**s+H.T**s)/2-k*w*w-lm*v*v+ca*(v-D)**2+(-(2-2*k)+e_*y+g*S)*(w-1)
                P=2/s-k+2/s*a_*y+p[0]*y*y+y*(p[1]*S+p[2]*x)+p[3]*(S*S-2*x*x)+p[4]*S*x+p[5]*x*x; sl[2]=min(sl[2],((f-P)[off]).min()/y**2); used[2]+=1
    print((m,n),'min Phi %.2e'%mPhi,'cells used',used,'min pointwise slack',['%.2e'%z for z in sl]); assert min(sl)>-1e-9,sl; assert mPhi>-1e-9
v=list(map(int,sys.argv[1:]))
for i in range(0,len(v),2): test(v[i],v[i+1])
