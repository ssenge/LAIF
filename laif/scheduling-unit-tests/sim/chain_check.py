# (1) polynomial identities at 60 digits, (2) F and K on dense grids, (3) the chain X2 >= min(A_H, A_L) - G on random instances, computed from the definitions
import numpy as np, random, math
import mpmath as mp
mp.mp.dps=60; s5=mp.sqrt(5); phi=(1+s5)/2; rho=(1+mp.sqrt(3+2*s5))/2; w=rho-1; s0=1/phi**2; b0=1-rho*s0
zero=lambda v: abs(v)<mp.mpf(10)**-50
random.seed(1)
for _ in range(400):  # polynomials of degree <= 4 in 3 variables: 400 random points at 60 digits
    t,e,T=[mp.mpf(random.randint(-10**9,10**9))/10**8 for _ in range(3)]
    S=s0+t; X=b0-e; Y=w*s0+e-t; B=X+Y
    ids={'sum=1':S+X+Y-1,
     'R':w*S**2+(phi-1)*(B**2-Y**2)-2*X*S-2*(1-w)*Y*S+(phi-2)*Y**2-(w**2*t**2+2*rho*e*t-e**2),
     'q':w*S-phi*X-w**2*Y-(-s0+phi*t+w*e),
     'K':w**2*t**2+2*rho*e*t-e**2+Y**2-2*phi**2*e*X*(1-X)-(w**2*t**2+(w*s0-t)**2+2*w*e*(s0+t)-2*phi**2*e*(b0-e)*(rho*s0+e)),
     'region2 h':2*rho*t-e+phi**2*(w*B**2-2*S*X)-((w-2*b0)+2*(rho-phi*w-w**2)*t+phi**2*w*t**2+e*(1+2*phi**2*t)),
     'region3 h':2*rho*t-e+phi**2*w*Y**2-(2*rho*t+phi**2*w*(w*s0-t)**2+e*(2*phi**2*w*(w*s0-t)-1)+phi**2*w*e**2),
     'thm1':(-rho+(2+rho-phi)*T**2+4*T*(1-T)+(1-T)**2-(rho*T-w)**2)+phi**3*(T-1/phi)**2}
    for k,v in ids.items(): assert abs(v)<mp.mpf(10)**-45,(k,v)
assert zero(w**2+w-phi) and zero(phi**2-rho-w**2) and zero(phi**2*b0-w**2) and zero(phi**3-rho**2-w**2)
R=(27+6*mp.sqrt(3))/23; z0=(3+mp.sqrt(3))/2; assert zero(z0**3/(z0**2+(z0-1)**3)-R)
assert min(R*(z**2+(z-1)**3)-z**3 for z in map(mp.mpf,np.linspace(1,50,5001)))>-mp.mpf(10)**-40 and R>1
print('identities ok',flush=True)
f=float; ph,rh,W,S0,B0=map(f,(phi,rho,w,s0,b0))
et=np.linspace(0,B0,1201)[:,None]; ta=np.linspace(0,1,3001)[None,:]; tt=-S0+ta*(W*S0+et+S0)
s=S0+tt;x=B0-et;y=np.maximum(W*S0+et-tt,0);b=x+y
prim=lambda v:np.where(s-W*v>0,(s-W*v)**2/(2*W),0); J=prim(y)-prim(b)
q=np.maximum(-S0+ph*tt+W*et,0); F=W**2*tt**2+2*rh*et*tt-et**2+ph**2*et*(W*y*y-2*J)-q*q/(ph+W)
i=np.unravel_index(F.argmin(),F.shape); d=tt**2+et**2; print('min F',F.min(),'at eta',et[i[0],0],'t',tt[i],' min F/(t^2+eta^2) for t^2+eta^2>1e-6:',(F/np.maximum(d,1e-9))[d>1e-6].min())
K=W**2*tt**2+2*rh*et*tt-et**2+y*y-2*ph**2*et*x*(1-x)-q*q/(ph+W); print('min K',K.min()); assert F.min()>-1e-12 and K.min()>0
random.seed(5); worst=1e9; wc=1e9
for it in range(40000):
    n=random.randint(1,14); Vi=lambda i:ph**2*(1-(i-.5)/n)
    c=[rh,rh,rh+random.random()*.8,Vi(1),Vi(2),Vi(3),1.5+random.random()*3]; c=[max(a,rh) for a in c]
    U=sorted(random.choice(c) for _ in range(n)); P=[]
    for u in U:
        P.append(random.choice([0,0,W,random.random()*W,W+1e-9,u,u,u-1 if u-1>W else u,W+random.random()*(u-W)]))
    tm=0;A=0;L=0;DD=[];xx=0;sh=0
    for u,p in zip(U,P):
        tm+=1
        if p<=W: tm+=p;A+=tm;sh+=1
        else:
            L+=1
            if u<=Vi(L)+1e-12: tm+=p;A+=tm;xx+=1
            else: DD.append((p,u))
    longs=[u for u,p in zip(U,P) if p>W]
    for p,_ in sorted(DD): tm+=p;A+=tm
    m=sorted(min(1+p,u) for u,p in zip(U,P)); O=sum((n-k)*v for k,v in enumerate(m)); X2=2*(rh*O-A)
    yy=len(DD);bb=xx+yy; eps=[u-rh for u in longs[:xx]]; Uu=min(longs[xx],ph**2) if yy else rh
    Rr=(ph*sh-bb)**2/ph-(yy-W*sh)**2; qq=max(0,W*sh-ph*xx-W**2*yy); G=qq*qq/(ph+W)
    AH=Rr+W*sh+(ph-1)*xx+(W*Uu*yy+W*(Uu-rh)*yy**2)+2*sum(a*(W*(bb-i)-sh) for i,a in enumerate(eps))
    AL=Rr+W*sh+(ph-1)*xx+yy**2+(2*W*Uu-1-ph)*yy+2*sum(a*(W*(xx-i)-yy-sh) for i,a in enumerate(eps))
    lo=(min(AH,AL) if yy else AH)-G; worst=min(worst,X2-lo); wc=min(wc,lo); assert X2>=lo-1e-6 and lo>=-1e-6,(n,U,P,X2,lo)
print('chain ok: min(X2-bound)=%.3e  min bound=%.4f'%(worst,wc))
