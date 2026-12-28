"""Second set of enclosures for the numbers in PROOF.md with mpmath.iv (outward rounding, 30 digits). Needs mpmath. Under two seconds."""
from fractions import Fraction as Q
from mpmath import iv
iv.dps = 30
def table(d,l1,l2,l3,l4,q):  # q = weight of |00> in the top vector; returns list (prob, lambda, mu)
    e=d-1; mu0=l1*q+l3*(1-q)+e*l2; tr1=l1*(1-q)+l3*q+(d*e-1)*l4; mu1=tr1/e
    assert not isinstance(q,Q) or mu0+tr1==1
    return [(l1*q,l1,mu0),(l1*(1-q),l1,mu1),(l3*(1-q),l3,mu0),(l3*q,l3,mu1),(e*l2,l2,mu0),((d*e-1)*l4,l4,mu1)]
def var(T,log): 
    z=[log(l/m) for p,l,m in T]; m=sum(p*x for (p,_,_),x in zip(T,z)); return sum(p*x*x for (p,_,_),x in zip(T,z))-m*m
I=lambda q: iv.mpf(q.numerator)/iv.mpf(q.denominator)
ilog=lambda q: iv.log(I(Q(q)))
def ivar(T):
    z=[(I(Q(p)),ilog(Q(l)/Q(m))) for p,l,m in T]; m=sum(p*x for p,x in z); return sum(p*x*x for p,x in z)-m*m
def delta(D):  # bracket of the root of e^{2x}(x-1)/(x+1)=D-1
    X=lambda x: iv.exp(2*I(x))*I(x-1)/I(x+1)
    lo,hi=Q(1),Q(10)
    while hi-lo>Q(1,10**12):
        m=((lo+hi)/2).limit_denominator(10**14)
        if (X(m)-(D-1)).b<0: lo=m
        elif (X(m)-(D-1)).a>0: hi=m
        else: break
    return iv.mpf([I(lo).a,I(hi).b])
def g(D): d=delta(D); return iv.log(iv.mpf(D))+1+iv.log((d+1)/(2*d))-d-iv.sqrt(d*d-1)
def rot(t): return (1-t*t)/(1+t*t),2*t/(1+t*t)
def mul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def build(d,lam,ts):
    l1,l3,l5,l2,m2,l4=lam
    (a,b),(c,s),(e,f),(p,q)=map(rot,ts)
    R=mul(mul([[a,b,0],[-b,a,0],[0,0,1]],[[c,0,s],[0,1,0],[-s,0,c]]),[[1,0,0],[0,e,f],[0,-f,e]])
    return R,p,q
def var56(d,lam,ts,cv,log,sqrt):
    R,p,q=build(d,lam,ts); l1,l3,l5,l2,m2,l4=lam; D=d-1; S=(l1,l3,l5)
    M00=sum(S[k]*R[k][0]**2 for k in range(3))+D*(l2*p*p+m2*q*q); Mxx=sum(S[k]*R[k][1]**2 for k in range(3))+D*(l2*q*q+m2*p*p)
    M0x=sum(S[k]*R[k][0]*R[k][1] for k in range(3))+D*(l2-m2)*p*q; mu=sum(S[k]*R[k][2]**2 for k in range(3))/D+(d*D-1)*l4/D
    tr=M00+Mxx+D*mu
    if isinstance(tr,Q): assert tr==1
    h=(M00-Mxx)/2; r=sqrt(cv(h*h+M0x*M0x)); mid=cv((M00+Mxx)/2); up,dn=mid+r,mid-r
    # weight of a vector v=(v0,vx) on the upper eigenvector of the 2x2 block: (|v|^2 + v.K v/r)/2, K = traceless part
    def w(v0,vx): n=cv(v0*v0+vx*vx); k=cv(h*(v0*v0-vx*vx)+2*M0x*v0*vx)/r; return (n+k)/2,(n-k)/2
    T=[]
    for k in range(3): x,y=w(R[k][0],R[k][1]); T+=[(S[k],1,x,up),(S[k],1,y,dn),(S[k],1,cv(R[k][2]**2),cv(mu))]
    for l,v in ((l2,(p,q)),(m2,(-q,p))): x,y=w(*v); T+=[(l,D,x,up),(l,D,y,dn)]
    T.append((l4,d*D-1,cv(l4)*0+1,cv(mu)))
    Z=[(cv(l*n)*x,log(cv(l))-log(m)) for l,n,x,m in T]; m=sum(P*z for P,z in Z); return sum(P*z*z for P,z in Z)-m*m
if __name__ == "__main__":
    for d, l1, l2, l3, q in ((2, "0.885", "0.0885", "0.0165", "0.81"), (3, "0.815", "0.0614", "0.019", "0.64"), (4, "0.768", "0.04", "0.0204", "0.467")):
        l1, l2, l3, q = map(Q, (l1, l2, l3, q)); l4 = (1 - l1 - l3 - (d - 1) * l2) / (d * (d - 1) - 1)
        v = ivar(table(d, l1, l2, l3, l4, q)); N = delta(d * d) ** 2 - 1; print(d, v, N); assert v.a > N.b
    for d, L, T in ((5, (727822, 157, 18763, 34189, 164), (2981, -4701, -1771, -73137)), (6, (16318, 709277, 180, 24716, 182), (2843, -139, 8881, 485))):
        L = [Q(x, 10**6) for x in L]; L.append((1 - L[0] - L[1] - L[2] - (d - 1) * (L[3] + L[4])) / (d * (d - 1) - 1)); assert min(L) > 0
        v = var56(d, L, [Q(x, 10**4) for x in T], I, iv.log, iv.sqrt); N = delta(d * d) ** 2 - 1; print(d, v, N); assert v.a > N.b
    print("g(46)", g(46), "g(47)", g(47)); assert g(46).b < 0 < g(47).a
    # the four cells of the table after (4) in PROOF.md, and the last interval (floating point, margins above 0.002)
    import math
    q = lambda x: 2 * x * x / (1 + math.exp(2 * x) * (x - 1) / (x + 1)); l = lambda x: x / (x + math.sqrt(x * x - 1)) + 1 / x; x0 = 1.19967864
    assert all(l(b) > q(a) for a, b in ((x0, 1.22), (1.22, 1.28), (1.28, 1.45))) and q(1.45) < 1 and q(2) < .5
