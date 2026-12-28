"""Checks of the proof of Theorem 2. (1) identities and constants; (2) F and K inequalities on fine grids and for all integer (n,s,x) up to n=120;
(3) on random instances: 2(rho OPT - ALG) >= min(A_H, A_L) - G, with ALG from an independent simulation (check_inc.py)."""
import numpy as np, random, math, time
from mpmath import mp, mpf, sqrt
from check_inc import alg, opt
mp.dps=40
PHI=(1+sqrt(5))/2; W=(-1+sqrt(1+4*PHI))/2; R0=1+W; S0=PHI**-2; B0=1-R0*S0
for a,b in ((W*W+W,PHI),(R0*W,PHI),(R0**2,R0+PHI),(PHI**2-R0,W**2),(PHI**3,R0**2+W**2),(PHI**2*B0,W**2),(R0**2-1,PHI+W),(R0,(1+sqrt(3+2*sqrt(5)))/2)): assert abs(a-b)<mpf(10)**-35
phi,w,r,s0,b0=map(float,(PHI,W,R0,S0,B0)); kap=1/(phi+w); t3=phi**-3; t2=w/r-s0
# 3.4
assert (1-b0)*phi**2*(1-w)>=.2487 and r*w**4/(4*phi**2)<=.1007
# 3.7 constants
c1=(2*w-1/w)*s0;c2=2+1/w;c3=2*r-c2+phi**2*c1
for e in (0,b0):
    assert c1+e-.1*c3-.2*phi**2*e-phi**2*c2*.01>=.022+.47*e and c1+e+c3*t2+2*phi**2*e*t2-phi**2*c2*t2*t2>=.25+e
def F(t,e,G=True):
    s=s0+t;x=b0-e;b=1-s;y=b-x
    v=np.clip(s/w,y,b); J=s*(v-y)-w*(v*v-y*y)/2
    B=w*y*y-2*J; q=w*s-phi*x-w*w*y
    return w*w*t*t+2*r*e*t-e*e+phi**2*e*B-kap*np.maximum(q,0)**2
def K(t,e):
    q=-s0+phi*t+w*e
    return w*w*t*t+(w*s0-t)**2+2*w*e*(s0+t)-2*phi**2*e*(b0-e)*(r*s0+e)-kap*np.maximum(q,0)**2
t,e=np.meshgrid(np.linspace(-s0,1/phi,3001),np.linspace(0,b0,601)); ok=t<=w*s0+e+1e-12
f=np.where(ok,F(t,e),1.);k=np.where(ok,K(t,e),1.)
print("min F",f.min(),"min F/(t^2+eta)",np.where(ok,f/(t*t+e+1e-15),9)[(t*t+e)>1e-9].min(),"min K",k.min()); assert f.min()>=-1e-12 and k.min()>.03
# integer check of the final bounds with the worst eps_i allowed
def bounds(n,s,x,us=None,U=None):
    b=n-s;y=b-x;V=lambda i:phi**2*(1-(i-.5)/n); q=w*s-phi*x-w*w*y;G=kap*max(q,0)**2
    R=(phi*s-b)**2/phi-(y-w*s)**2
    lo=max(r,V(x+1)) if U is None else U; lo=min(lo,phi**2)
    i=np.arange(1,x+1); cap=(V(x)-r) if x else 0.
    e=(np.array(us[:x])-r) if us is not None else None
    H=w*(b-i+1)-s; L=w*(x-i+1)-y-s
    sH=2*np.sum(e*H) if e is not None else 2*np.sum(np.minimum(H,0))*cap
    sL=2*np.sum(e*L) if e is not None else 2*np.sum(np.minimum(L,0))*cap
    AH=R+w*s+(phi-1)*x+(w*lo*y+w*(lo-r)*y*y if y else 0)+sH
    AL=R+w*s+(phi-1)*x+y*y+(2*w*lo-1-phi)*y+sL if y else 1e18
    return min(AH,AL)-G
worst=9e9
for n in range(1,121):
    for x in range(0,int(b0*n+.5+1e-12)+1):
        for s in range(0,n-x+1): worst=min(worst,bounds(n,s,x)/n)
print("min over integer (n,s,x), n<=120, of bound/n:",worst); assert worst>0
# chain on random instances
rnd=random.Random(5);t0=time.time();cnt=0;gap=9
while time.time()-t0<25:
    n=rnd.choice((1,2,3,4,5,8,13,30)); top=rnd.choice((1.95,2.2,2.7,4)); J=[]
    for _ in range(n):
        u=rnd.choice((r,rnd.uniform(r,top)));J.append((u,min(u,rnd.choice((0.,w,w+1e-9,u-1,u,u,rnd.uniform(0,u),rnd.uniform(w,u))))))
    J.sort(key=lambda j:(j[0],rnd.random()))
    lg=[u for u,p in J if p>w+1e-12]; s=n-len(lg); x=0
    for i,u in enumerate(lg,1):
        if i<=(1-u/phi**2)*n+.5+1e-12:
            assert x==i-1; x=i
    lb=bounds(n,s,x,lg,lg[x] if x<len(lg) else None); X2=2*(r*opt(J)-alg(J)); cnt+=1
    assert X2>=lb-1e-7,(J,X2,lb); assert lb>0; gap=min(gap,X2-lb)
print("random instances",cnt,"smallest X2 - bound",gap,"ok")
