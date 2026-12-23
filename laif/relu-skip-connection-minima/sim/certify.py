"""Run with python3 certify.py. Only integer arithmetic, standard library."""
from math import isqrt
from fractions import Fraction
from pathlib import Path
assert __debug__
D = 10**155

class I:
    # [l/D, h/D]
    def __init__(self,l,h):
        assert l<=h
        self.l,self.h=l,h
    def __neg__(a):
        return I(-a.h,-a.l)
    def __add__(a,b):
        b=iv(b)
        return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return b+(-a)
    def __mul__(a,b):
        b=iv(b)
        p=[x*y for x in (a.l,a.h) for y in (b.l,b.h)]
        return I(min(p)//D,-((-max(p))//D))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=iv(b)
        assert b.l>0
        return a*I(D*D//b.h,-((-D*D)//b.l))
    def sqrt(a):
        assert a.l>=0
        return I(isqrt(D*a.l),isqrt(D*a.h)+1)
    def mag(a): return max(-a.l,a.h)

def iv(x):
    if isinstance(x,I): return x
    t=Fraction(x)*D
    return I(t.numerator//t.denominator,-((-t.numerator)//t.denominator))

def atan(x):
    for _ in range(4):
        x=x/(1+(1+x*x).sqrt())
    assert x.mag()*10<=D
    q=-x*x
    v=iv(0)
    for i in reversed(range(70)):
        v=iv(1)/(2*i+1)+v*q
    return 16*(v*x+I(-D//10**140,D//10**140))

P=2*atan(iv(1))  # pi/2
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def polar(x):
    r=dot(x,x).sqrt()
    return r,[a/r for a in x]

def evaluate(W,T):
    # Derivatives of (pi/2)F
    m,d=len(W),len(W[0])
    H=[[iv(0) for _ in range(m*d)] for _ in range(m*d)]
    G=[]
    teacher_angles=[[None]*len(T) for _ in W]
    A=list(map(polar,W+T))
    for i,(r,u) in enumerate(A[:m]):
        g=[P*x for x in W[i]]
        N=[[iv(0) for _ in range(d)] for _ in range(d)]
        for j,(t,v) in enumerate(A):
            if i==j: continue
            c=dot(u,v)
            a=[y-c*x for x,y in zip(u,v)]
            b=[x-c*y for x,y in zip(u,v)]
            s=dot(a,a).sqrt()
            assert s.l>D//10**8
            f=atan(c/s)
            if j>=m: teacher_angles[i][j-m]=f
            w=t if j<m else -t
            for p in range(d):
                g[p]+=w*(s*u[p]+f*v[p])
                for q in range(d):
                    delta=int(p==q)
                    N[p][q]+=w/r*(s*(delta-u[p]*u[q])+a[p]*a[q]/s)
                    if j<m:
                        H[i*d+p][j*d+q]=delta*f+s*u[p]*v[q]+a[p]*b[q]/s
        for p in range(d):
            for q in range(d):
                H[i*d+p][i*d+q]=N[p][q]+int(p==q)*P
        if i==0: first=N
        G.extend(g)
    return G,H,first,teacher_angles

def check_pd(H,power):
    n=len(H)
    B=[row[:] for row in H]
    for i in range(n):
        B[i][i]-=iv('1e-'+str(power))
        assert B[i][i].l>0, (i,B[i][i].l)
        for j in range(i+1,n):
            c=B[j][i]/B[i][i]
            for k in range(i+1,n):
                B[j][k]-=c*B[i][k]

def run(strict,d):
    if strict:
        name,eps,r,h,g='center.txt','.015',45,20,90
    else:
        name,eps,r,h,g='split_center.txt','.01',17,2,23
    W=[[iv(x) for x in line.split()]+[iv(0)]*(d-3)
       for line in Path(__file__).with_name(name).read_text().splitlines()]
    e=iv(eps)
    T=[[iv(x) for x in row]+[iv(0)]*(d-3) for row in
       [[0,0,1],[1,-1,1],[-1,2,3],[2,1,0],[-2*e,e,0]]]
    if d>=5:
        T[3][3]=T[4][4]=iv('1e-100')
    G=evaluate(W,T)[0]
    assert max(x.mag() for x in G)*10**g<D
    R=D//10**r
    box=[[x+I(-R,R) for x in row] for row in W]
    _,H,N,angles=evaluate(box,T)
    check_pd(H,h)
    if strict:
        from itertools import permutations
        det=iv(0)
        for perm in permutations(range(5)):
            z=iv(1)
            for i,j in enumerate(perm):
                z*=angles[i][j]*(-1)**sum(t>j for t in perm[:i])
            det+=z
        assert det.l>0 or det.h<0
    if not strict:
        assert box[0][2].l>0
        check_pd([[x for j,x in enumerate(row) if j!=2]
                  for i,row in enumerate(N) if i!=2],5)
    print(name,d,'passed')
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    for d in (3,4,5,6):
        for strict in (True,False): run(strict,d)
