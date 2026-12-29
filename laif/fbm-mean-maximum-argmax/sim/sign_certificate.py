"""COMPUTER-ASSISTED: enclosure of I2 over r=1/(1+e^-X), y=1/(1+e^-Y), (X,Y) in [-10,14]x[-16,16]; tails by hand in PROOF.md, Section 2.
Proves 0.226 < c = -2 I2 < 0.257. Needs python-flint, about 70 s.
Arb balls with first derivatives (duals). On a box: |int f - |B| f(mid)| <= |B| (rad f_X * wX/4 + rad f_Y * wY/4)."""
import sys, heapq
from flint import arb, ctx
ctx.prec=64
PI=arb.pi(); K=2*(2/PI).sqrt()
class D:
    __slots__=("v","x","y")
    def __init__(s,v,x=0,y=0): s.v=v; s.x=x; s.y=y
    def __add__(a,b): return D(a.v+b.v,a.x+b.x,a.y+b.y) if isinstance(b,D) else D(a.v+b,a.x,a.y)
    __radd__=__add__
    def __neg__(a): return D(-a.v,-a.x,-a.y)
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b): return D(a.v*b.v,a.x*b.v+a.v*b.x,a.y*b.v+a.v*b.y) if isinstance(b,D) else D(a.v*b,a.x*b,a.y*b)
    __rmul__=__mul__
    def f(a,v,d): return D(v,d*a.x,d*a.y)
    def inv(a): i=1/a.v; return a.f(i,-i*i)
    def __truediv__(a,b): return a*b.inv() if isinstance(b,D) else a*(1/arb(b))
    def sqrt(a): q=a.v.sqrt(); return a.f(q,1/(2*q))
    def log(a): return a.f(a.v.log(),1/a.v)
    def atan(a): return a.f(a.v.atan(),1/(1+a.v*a.v))
def sig(z):                                   # logistic and its complement, monotone enclosures
    f=lambda w:1/(1+(-w).exp()); lo,hi=arb(z.lower()),arb(z.upper())
    return f(lo).union(f(hi)), f(-hi).union(f(-lo))
def G(X,Y):
    rv,lv=sig(X); yv,zv=sig(Y)
    r=D(rv,rv*lv,arb(0)); l=D(lv,-rv*lv,arb(0)); y=D(yv,arb(0),yv*zv); z=D(zv,arb(0),-yv*zv)
    s=l*y; p=l*z; u=r+s; om=r+p
    sr=r.sqrt(); sl=l.sqrt(); yz=(y*z).sqrt(); t=D((Y/2).exp(),arb(0),(Y/2).exp()/2)   # t=sqrt(s/p)
    L=(1+r/s).log(); Phi=t.atan(); Psi1=(t/sr).atan()
    q=(r*om*(1+p)).sqrt(); mr=-sr*(2*s+s*p+l*(p-s-s*p))/(1+q)                          # m - sqrt r,  m = sqrt r * q
    x2=t*((1+p)/om).sqrt(); x1=t/sr
    d=-(t*l*p)/((r*om).sqrt()*((r*(1+p)).sqrt()+om.sqrt()))                            # x2-x1
    S=r*s*Phi+sr*q*(d/(1+x1*x2)).atan()+mr*Psi1
    # A = K/sqrt(l); s,p of size l
    a=-(PI*sr*((s-p)*arb(0.5)+(p*om).sqrt())+2*S/sl-sl*yz*L-r*sl*(l*Phi/l+(z-y)*(PI/2-Phi)+yz*(4*l*y*z).log()))
    return L*a*(2/PI)*sl/sr*y*z               # K/sqrt(2 pi)=2/pi
def box(a,b,c,d):
    m=G(arb((a+b)/2),arb((c+d)/2)).v; g=G(arb((a+b)/2,(b-a)/2),arb((c+d)/2,(d-c)/2)); V=(b-a)*(d-c)
    return V*m, V*(float(g.x.rad())*1.0000001*(b-a)/4+float(g.y.rad())*1.0000001*(d-c)/4), float(g.x.rad())*(b-a)>float(g.y.rad())*(d-c)
if __name__=="__main__":
    N=int(sys.argv[1]) if len(sys.argv)>1 else 700000; h=[]; n=0
    for i in range(-20,28):
        for j in range(-32,32):
            c=(i/2,i/2+.5,j/2,j/2+.5); v,e,w=box(*c); n+=1; heapq.heappush(h,(-e,c,w,v))
    while n<N:
        e,c,w,v=heapq.heappop(h); a,b,cc,d=c
        if w: L2=((a,(a+b)/2,cc,d),((a+b)/2,b,cc,d))
        else: L2=((a,b,cc,(cc+d)/2),(a,b,(cc+d)/2,d))
        for k in L2: v,e,w=box(*k); n+=1; heapq.heappush(h,(-e,k,w,v))
    tot=arb(0); err=arb(0)
    for e,c,w,v in h: tot+=v; err+=arb(-e)*(1+arb(2)**-40)
    print("boxes",len(h),"midpoint sum",tot,"remainder <=",err,"enclosure",arb(tot.mid(),(tot.rad()+err).upper()))
    I=tot+arb(0,1)*(err+arb("0.0030")); c=-2*I; print("c in",c); assert c>arb("0.226") and c<arb("0.257")
