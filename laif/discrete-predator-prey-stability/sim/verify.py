# W decreases along the ORIGINAL map; random (d,r,K,alpha,gamma) in the proved range, 60% at its upper end
import numpy as np, sys
g=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0); bad=0; worst=-9.; n=0; rel=[]
for it in range(6000):
    d=10**g.uniform(-4,4); r=10**g.uniform(-4,5); th=max(1.5,1+d/2)*(1 if g.random()<.6 else 1+10**g.uniform(-3,3))
    K,al,ga0=10**g.uniform(-2,2,3); gK=d+(1+d)/th; ga=gK/K
    e=d/(1+d); xs=d/ga; ys=r*(1-d/gK)/al; b=al*ys
    if d<=1: m=max(.75,1-4*e);q=1;R=-.25+e/2*(th-1.5)
    else: m,q=(.77,.95) if e<=2/3 else (.8,.85) if e<=.75 else (.8,.8) if e<=6/7 else (.8,.7); R=th/2-1
    C=lambda u:1+m*u+q*u*u; C0=C(-e)
    k=K/xs
    x=np.r_[k*g.random(300),k*10**-g.uniform(0,9,300),np.exp(g.normal(0,1,300)*10**g.uniform(-3,.5,300))]; x=x[x<=k]
    y=np.exp(g.normal(0,1,len(x))*10**g.uniform(-3,1.2,len(x)))
    # aim some y at x'=x-like and x'->large
    X,Y=x*xs,y*ys; X1=(1+r)*X/(1+r*X/K+al*Y); Y1=(1+ga*X)*Y/(1+d); x1,y1=X1/xs,Y1/ys
    def parts(x,y):
        u=e*(x-1); L=np.log(x)
        return [ (q*u**3/3)/b,(m-q*e)*u*u/2/b, C0*u/b,-e*C0*L/b, -e*L,(1-m)*u,R*u*u, y*C(u),-np.log(y)]
    A=np.array(parts(x,y));B=np.array(parts(x1,y1)); D=(B-A).sum(0); s=(abs(A)+abs(B)).sum(0)
    t=D/s; ok=np.isfinite(t); n+=ok.sum(); worst=max(worst,t[ok].max()); bad+=(t[ok]>1e-14).sum()
print('states',n,'violations beyond rounding',bad,'max of relative increment %.2e'%worst)
