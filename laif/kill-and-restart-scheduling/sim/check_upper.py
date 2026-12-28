"""Exact certificate for Theorem B (UPPER.md): rational polynomials k, pi satisfy (C1)-(C5) on 0 <= x <= D <= L.
Polynomials in (D,t), x = tD, are shown to be >= 0 through Bernstein coefficients with subdivision; all arithmetic in Fractions."""
from fractions import Fraction as Q
from math import comb, factorial
def cert(P,box,depth=0):
    """P: dict (i,j)->coef of D^i t^j; box=(a,b,c,d). True if P>=0 on the box (Bernstein test with subdivision)."""
    n=max(i for i,_ in P);m=max(j for _,j in P)
    a,b,c,d=box; M=[[Q(0)]*(m+1) for _ in range(n+1)]
    for (i,j),v in P.items():               # substitute D=a+(b-a)X, t=c+(d-c)Y
        if v:
            for p in range(i+1):
                u=v*comb(i,p)*a**(i-p)*(b-a)**p
                if u:
                    for q in range(j+1): M[p][q]+=u*comb(j,q)*c**(j-q)*(d-c)**q
    ok=True
    B1=[[sum(Q(comb(i,p),comb(n,p))*M[p][q] for p in range(i+1)) for q in range(m+1)] for i in range(n+1)]
    for i in range(n+1):
        for j in range(m+1):
            v=sum(Q(comb(j,q),comb(m,q))*B1[i][q] for q in range(j+1))
            if v<0:
                if i in (0,n) and j in (0,m): return False   # value at a corner: a true counterexample
                ok=False
    if ok: return True
    if depth>14: return False
    if depth%2==0 or m==0: h=(a+b)/2; return cert(P,(a,h,c,d),depth+1) and cert(P,(h,b,c,d),depth+1)
    h=(c+d)/2; return cert(P,(a,b,c,h),depth+1) and cert(P,(a,b,h,d),depth+1)
def add(P,R,f=1):
    S=dict(P)
    for e,v in R.items(): S[e]=S.get(e,Q(0))+f*v
    return S
def mul(P,R):
    S={}
    for (i,j),v in P.items():
        for (p,q),w in R.items(): S[i+p,j+q]=S.get((i+p,j+q),Q(0))+v*w
    return S
def verify(L,c,k,pi):
    C=L*(c-1)/2; one=Q(1); D=lambda co:{(i,0):Q(v) for i,v in enumerate(co)}      # polynomial in D
    X=lambda co:{(i,i):Q(v) for i,v in enumerate(co)}                              # same polynomial at x=tD
    der=lambda co:[i*v for i,v in enumerate(co)][1:] or [Q(0)]
    K=[Q(0)]+[v/(i+1) for i,v in enumerate(k)]                                     # antiderivative of k
    w=[u+v for u,v in zip(k,der(k)+[Q(0)])]; W=[Q(0)]+[v/(i+1) for i,v in enumerate(w)]
    box=(Q(0),L,Q(0),Q(1)); neg=lambda P:{e:-v for e,v in P.items()}
    r={}
    r['C1 k non-increasing']=cert(neg(D(der(k))),box)
    r['C2 k+k\' non-increasing']=cert(neg(D(der(w))),box)
    r['C3 pi non-increasing']=cert(neg(D(der(pi))),box)
    # C4: 2 pi + D pi' - 2 - L K(D)/D - L k(D) + 2C e^{-D} >= 0; e^{-D} >= Taylor polynomial of odd degree 11
    P=add(add(D([2*v for v in pi]),{(i,0):i*v for i,v in enumerate(pi)}),{(0,0):Q(2)},-1)
    P=add(add(P,D(K[1:]),-L),D(k),-L); P=add(P,{(i,0):Q((-1)**i,factorial(i)) for i in range(12)},2*C)
    r['C4']=cert(P,box)
    # C5: (L-x)[k(0)-k(D)+W(x)+(L-x) avg - pi(D)] - (L-D) pi'(D) >= 0, avg=(W(D)-W(x))/(D-x)
    avg={}
    for i,v in enumerate(W):
        for a in range(i): avg[i-1,a]=avg.get((i-1,a),Q(0))+v                       # (D^i-x^i)/(D-x)=sum x^a D^(i-1-a)
    Lx={(0,0):L,(1,1):-one}; R=add(add(add({(0,0):k[0]},D(k),-1),X(W)),mul(Lx,avg)); R=add(R,D(pi),-1)
    r['C5']=cert(add(mul(Lx,R),mul({(0,0):L,(1,0):-one},D(der(pi))),-1),box)
    return r
if __name__=="__main__":
    import json,os
    d=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"upper_cert.json")))
    L,c=Q(d["L"]),Q(d["c"]); k=[Q(v) for v in d["k"]]; pi=[Q(v) for v in d["pi"]]
    r=verify(L,c,k,pi); print("L",L,"c",c,"k",k,"pi",pi); print(r); assert all(r.values())
    r2=verify(L,Q(5),k,pi); assert not all(r2.values())   # sanity: the test can fail
    print("certificate ok")
