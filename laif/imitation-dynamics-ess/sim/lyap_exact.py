# Independent first Lyapunov coefficient (projection normal form) of zeta'=(1+zeta)(f(a)-<x,f(a)>), a=v+c.P zeta+K P zeta, f'(v)=1.
# n=4: exact Gaussian rationals; n=3: 50 digits. Compares N Re(c1)/8 with formula (M); b=f2/f1, g=f3/f1, beta'=g-b^2.
from fractions import Fraction as F
import mpmath as mp
mp.mp.dps=50
class G:
    def __init__(s,r,i=0): s.r=F(r);s.i=F(i)
    def _c(o): return o if isinstance(o,G) else G(o)
    def __add__(s,o): o=G._c(o);return G(s.r+o.r,s.i+o.i)
    __radd__=__add__
    def __neg__(s): return G(-s.r,-s.i)
    def __sub__(s,o): return s+(-G._c(o))
    def __rsub__(s,o): return G._c(o)-s
    def __mul__(s,o): o=G._c(o);return G(s.r*o.r-s.i*o.i,s.r*o.i+s.i*o.r)
    __rmul__=__mul__
    def conjugate(s): return G(s.r,-s.i)
    def __truediv__(s,o): o=G._c(o);d=o.r**2+o.i**2;return s*G(o.r/d,-o.i/d)
    @property
    def real(s): return s.r
def solve(A,y):
    n=len(y);M=[list(A[i])+[y[i]] for i in range(n)]
    for k in range(n):
        q=max(range(k,n),key=lambda i:abs(complex(float(M[i][k].real),float((M[i][k]*mi).real))));M[k],M[q]=M[q],M[k]
        M[k]=[e/M[k][k] for e in M[k]]
        for i in range(n):
            if i!=k: h=M[i][k];M[i]=[u-h*v for u,v in zip(M[i],M[k])]
    return [r[-1] for r in M]
def run(p,K,c,q,om,b,g,one,im,e3=None,nu=0):
    global mi; mi=-1*im
    n=len(p);R=range(n);cj=lambda v:[x.conjugate() for x in v]
    av=lambda v:sum((p[i]*v[i] for i in R),0*one)
    a=lambda x:[sum(((K[i][j]+c[j])*p[j]*x[j] for j in R),0*one) for i in R]
    mul=lambda *v:[__import__('functools').reduce(lambda s,t:s*t,[w[i] for w in v]) for i in R]
    ce=lambda v:[e-av(v) for e in v]
    # field: order2 = (b/2)a^2-<> + z(a-<a>) - <z a>; order3 = g/6 a^3-<> + z((b/2)a^2-<(b/2)a^2>) - z<z a> - <z (b/2) a^2>
    def B(x,y):
        ax,ay=a(x),a(y);A2=ce(mul(ax,ay));m=av(mul(x,ay))+av(mul(y,ax));cx,cy=ce(ax),ce(ay)
        return [b*A2[i]+x[i]*cy[i]+y[i]*cx[i]-m for i in R]
    def C(x,y,z):
        o=[g*e for e in ce(mul(a(x),a(y),a(z)))]
        for u,v,w in ((x,y,z),(y,x,z),(z,x,y)):
            av2=mul(a(v),a(w));m=av(mul(u,av2));cc=ce(av2);l=av(mul(v,a(w)))+av(mul(w,a(v)))
            o=[o[i]+b*u[i]*cc[i]-u[i]*l-b*m for i in R]
        return o
    lin=ce
    qb=cj(q);N=av(mul(q,qb))
    L=[[K[i][j]*p[j]-p[j] for j in R] for i in R]
    res=[x-om*im*y for x,y in zip(ce(a(q)),q)];assert all(abs(float((r*r.conjugate()).real))<1e-60 for r in res)
    ad=[sum((p[i]*qb[i]*K[i][j]*p[j] for i in R),0*one)-om*im*p[j]*qb[j] for j in R];assert all(abs(float((r*r.conjugate()).real))<1e-60 for r in ad)
    h11=solve([[-1*L[i][j]*one for j in R] for i in R],B(q,qb))
    h20=solve([[(2*om*im if i==j else 0*one)-L[i][j] for j in R] for i in R],B(q,q))
    pr=lambda v:av(mul(qb,v))/N
    tot=pr(C(q,q,qb))+2*pr(B(q,h11))+pr(B(qb,h20)); nf=(N*tot).real/16
    V=av(mul(q,q,qb));X=av(mul(q,q,q));ab=lambda x:(x*x.conjugate()).real;v3=0
    if e3: v3=ab(av(mul(q,q,e3)))/av(mul(e3,e3)).real
    sg=av(mul(c,q));w2=om*om
    M=b*w2/16*(ab(V)-ab(X))/N.real-(v3*w2*(b*(w2+nu*nu)+nu*(1+b*b*w2))/(8*(nu*nu+4*w2)) if e3 else 0)+(g-b*b)*w2/16*(sg*V.conjugate()).real
    return nf,M
p=[F(1,18)]*2+[F(8,18)]*2; e1=[24,24,-3,-3];e2=[16,-16,7,-7];e3=[7,-7,-2,2];one,im=G(1),G(0,1)
q=[G(x,y) for x,y in zip(e1,e2)];E3=[G(x) for x in e3]
for om,nu,c,b,g in [(F(1),F(1,20),[0]*4,1,1),(F(3,2),F(2,7),[3,5,-1,0],F(5,3),F(-7,4)),(F(1),F(1,1000),[8,0,-1,0],F(-2),F(3)),(F(1),F(1,1000),[0]*4,1,1),(F(2,3),F(3),[1,-1,2,-2],F(1,7),F(9))]:
    K=[[om/72*(e1[i]*e2[j]-e2[i]*e1[j])-nu/9*e3[i]*e3[j] for j in range(4)] for i in range(4)]
    nf,M=run(p,K,[G(x) for x in c],q,om,b,g,one,im,E3,nu);assert nf==M,(nf,M);print('n4 exact equal: om',om,'nu',nu,'c',c,'b',b,'g',g,'value',nf,float(nf))
m=mp.mpf;one,im=mp.mpc(1),mp.mpc(0,1);p=[m(1)/2,m(1)/4,m(1)/4];K=[[0,1,-1],[-1,0,2],[1,-2,0]];K=[[m(x) for x in r] for r in K]
q=[one,mp.mpc(-1,mp.sqrt(2)),mp.mpc(-1,-mp.sqrt(2))]
for l,b,g in [(0,.5,.5),(4,.5,.5),(8,.5,.5),(12,.5,.5),(20,.5,.5),(-3,1.25,-2.5)]:
    nf,M=run(p,K,[m(-l)*one,m(l)*one,m(l)*one],q,1/mp.sqrt(2),m(b),m(g),one,im);assert abs(nf-M)<1e-40;print('n3 L',l,'b',b,'g',g,mp.nstr(nf,12))
w=mp.expjpi(m(2)/3);p=[m(1)/3]*3;K=[[m(x) for x in r] for r in [[0,1,-1],[-1,0,1],[1,-1,0]]]
nf,M=run(p,K,[0*one]*3,[one,w,w*w],1/mp.sqrt(3),m(-1),m(.7),one,im);assert abs(nf-M)<1e-40;print('n3 cyclic, b=-1',mp.nstr(nf,12))
