# Exact checks of section 6.1, 6.3, 6.4 and Lemma 6.2.
import itertools, random, time, sys
from fractions import Fraction as Fr
import numpy as np, sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy import QQ
t00=time.time()
def say(*a): print(f"[{time.time()-t00:6.0f}s]",*a,flush=True)
# ---------- (a) identities, from the probabilistic definition (u,v = marks of single and double hits, Z = background)
u,v,U,V,Z,Y,x,y,b=sp.symbols('u v U V Z Y x y b')
g=lambda x:(1-x)**2+2*x*(1-x)*u+x**2*v
h=lambda x:(1-x)**2+2*x*(1-x)*U+x**2*V
s,r,S,R=u-1,v-2*u+1,U-1,V-2*U+1
z,w=4*(Z-1),4*(Y-1)
E=sp.expand
assert E(g(x)-(1+2*x*s+x**2*r))==0
sig,Sig=g(1)-1,h(1)-1
gg=sp.Poly(E(g(y)*h(y)),y)
n3,n2=gg.coeff_monomial(y),gg.coeff_monomial(y**2)
n0=sum(gg.coeff_monomial(y**j) for j in (2,3,4))
A=sp.Poly(E((g(x)**2-g(2*x))*h(x)**2),x).coeff_monomial(x**2)
AA=sp.Poly(E((h(x)**2-h(2*x))*g(x)**2),x).coeff_monomial(x**2)
assert E(n3-2*s-2*S)==0 and E(n2-r-R-4*s*S)==0 and E(n0-r-R-sig*Sig)==0 and E(A-4*s**2+2*r)==0
e,ee=2*s*(s+S)-sig*Sig/2, 2*S*(s+S)-sig*Sig/2
assert E(r-(n0-A-n2)/2-e)==0 and E(R-(n0-AA-n2)/2-ee)==0
assert E(2*s-(g(x)-1)/x+x*r)==0 and E(-2*s-(h(x)-1)/x+n3+x*R)==0
def bc(expr,var,k): return sp.diff(expr,var,k).subs(var,0)/sp.factorial(k)
F,FF=sp.exp(b*z)*h(b),sp.exp(b*w)*g(b)
C1,C1m,C2,C2m=[E(q) for q in (bc(F,b,1),bc(FF,b,1),bc(F,b,2),bc(FF,b,2))]
sq=E(2*bc(sp.exp(b*(z+w)),b,2)); n1=E(sp.diff(F*g(x)*h(x),b,x).subs({b:0,x:0}))
rhs=-4*sig*Sig+8*s*(C1-C1m)+4*C2+4*C2m-sq-4*n1+4*A+4*AA+4*n0
assert E((z-w)**2-rhs)==0
assert E((z-w)**2-(rhs-4*n1))!=0
say("(a) n3 n2 n0 A A' (P) (I2) (L): all hold")
# ---------- polynomials in s,r,S,R as dicts with Fraction coefficients
def mul(p,q,J=None):
    o={}
    for a,c in p.items():
        for d,f in q.items():
            k=tuple(i+j for i,j in zip(a,d))
            if J is None or sum(k)<=J: o[k]=o.get(k,0)+c*f
    return {k:c for k,c in o.items() if c}
def add(p,q,c=1):
    o=dict(p)
    for k,f in q.items(): o[k]=o.get(k,0)+c*f
    return {k:f for k,f in o.items() if f}
ONE={(0,0,0,0):Fr(1)}
def G(x,side):
    x=Fr(x); o=dict(ONE)
    if x: o[(1,0,0,0) if side==0 else (0,0,1,0)]=2*x; o[(0,1,0,0) if side==0 else (0,0,0,1)]=x*x
    return o
def Phi(t,J=None):
    p=ONE
    for side in (0,1):
        for a in t[side]: p=mul(p,G(a,side),J)
    return p
SIG=mul(add(G(1,0),ONE,-1),add(G(1,1),ONE,-1)); TWOS={(1,0,0,0):Fr(2)}
def pool(atoms,m):
    cf=[c for n in range(m+1) for c in itertools.combinations_with_replacement(atoms,n)]
    return [(c,d) for c in cf for d in cf if sum(c)==sum(d) and c]
def solve(cols,rhs,extra=()):
    """exact solution of sum_j x_j cols_j = rhs (dicts), extra = linear conditions as (vector); returns list or None"""
    keys=sorted(set().union(*[set(c) for c in cols],set(rhs)))
    M=[[sp.QQ(c.get(k,0).numerator,c.get(k,0).denominator) if k in c else QQ(0) for c in cols]+[QQ(rhs[k].numerator,rhs[k].denominator) if k in rhs else QQ(0)] for k in keys]
    for v in extra: M.append([QQ(int(q)) for q in v]+[QQ(0)])
    dm=DomainMatrix(M,(len(M),len(cols)+1),QQ).to_sparse()
    rr,piv=dm.rref()
    if len(cols) in piv: return None
    d=rr.to_Matrix(); sol=[Fr(0)]*len(cols)
    for i,p in enumerate(piv): q=d[i,len(cols)]; sol[p]=Fr(int(q.p),int(q.q))
    return sol
# ---------- (b) Lemma 6.1 exactly, with sum kappa = sum nu = 0
qa=[Fr(1,4),Fr(1,2),Fr(3,4),Fr(1)]
tests=[((1,),(1,)),((Fr(1,2),),(Fr(1,2),)),((1,),(Fr(1,2),Fr(1,2))),((Fr(3,4),),(Fr(1,2),Fr(1,4))),((Fr(1,3),Fr(2,3)),(1,)),((Fr(2,5),),(Fr(1,5),Fr(1,5)))]
for tb in tests:
    m=max(len(tb[0]),len(tb[1]))+2      # Lemma 6.1 allows this many sources per side
    P=pool(qa,m); random.Random(1).shuffle(P); P=P[:330]+[((),())]
    ph=[Phi(t) for t in P]; n=len(P)
    rhs=mul({k:-c for k,c in SIG.items()},add(Phi(tb),ONE,-1))
    cols=[mul(TWOS,q) for q in ph]+ph
    sol=solve(cols,rhs,[[1]*n+[0]*n,[0]*n+[1]*n])
    only=solve(ph,rhs)
    chk=None
    if sol:
        acc={}
        for c,q in zip(sol,cols):
            if c: acc=add(acc,q,c)
        chk=(acc==rhs)
    say("(b) type",[[str(a) for a in q] for q in tb],"m",m,"pool",n,"solution",sol is not None,"re-multiplied equal:",chk,"| without the 2s terms:",only is not None)
# control: the signal without '-1' (Phi_b instead of Phi_b - 1) needs sum kappa != 0
tb=tests[0]; P=pool(qa,3)+[((),())]; ph=[Phi(t) for t in P]; n=len(P)
say("(b) control, -sig sig' Phi_b with sum kappa = 0 (must be False):",solve([mul(TWOS,q) for q in ph]+ph,mul({k:-c for k,c in SIG.items()},Phi(tb)),[[1]*n+[0]*n]) is not None)
# ---------- (c) finite closed set modulo M^(J+1), and identity (A) numerically
def closed(J,P):
    base=[]; keep=[]; dim=0; piv={}
    order=[((Fr(1,2),),(Fr(1,2),))]+P
    for t in order:                                   # greedy exact elimination
        q=add(Phi(t,J),ONE,-1); f=dict(q)
        while f:
            k=min(f)
            if k in piv: f=add(f,piv[k],-f[k])
            else:
                piv[k]={a:c/f[k] for a,c in f.items()}; keep.append(t); break
    return keep
for J in (2,3,4):
    P=pool(qa,J+1); random.Random(J).shuffle(P); P.sort(key=lambda t:len(t[0])+len(t[1]))
    B=closed(J,P); ph=[add(Phi(t,J),ONE,-1) for t in B]; K,N,ok=[],[],True
    for q in ph:
        sol=solve([mul(TWOS,f,J) for f in ph]+ph,mul({k:-c for k,c in SIG.items()},q,J))
        if sol is None: ok=False; break
        K.append(sol[:len(B)]); N.append(sol[len(B):])
    say(f"(c) J={J}: |B|={len(B)}, closure (I1') solvable for every b:",ok, "max |kappa|",float(max(abs(c) for q in K for c in q)) if ok else None)
    if J==3 and ok: KB,KK,NN=B,K,N
# identity (A) at random points, product weight w
gx,gw=np.polynomial.legendre.leggauss(400)
mu=1.5+gx/2; wt=gw/2
bump=np.exp(-1/((mu-1)*(2-mu))); c0=(bump*wt).sum(); bump/=c0
dbump=bump*((3-2*mu)/((mu-1)**2*(2-mu)**2))           # derivative of the bump
val=lambda t,pt:float(np.prod([1+2*float(a)*pt[0]+float(a)**2*pt[1] for a in t[0]])*np.prod([1+2*float(a)*pt[2]+float(a)**2*pt[3] for a in t[1]]))
rng=np.random.default_rng(5); H,t0=20.,2.
KKf=np.array(KK,float); NNf=np.array(NN,float); d=len(KB)
for trial in range(4):
    uu=rng.random(4); pt=(uu[0]-1,uu[1]-2*uu[0]+1,uu[2]-1,uu[3]-2*uu[2]+1)
    f=np.array([val(t,pt)-1 for t in KB]); ss=(2*pt[0]+pt[1])*(2*pt[2]+pt[3])
    DN=np.array([bump,bump*mu,-dbump,-(bump+mu*dbump)])
    def tab(t): return (DN[:,None,:]*wt*np.exp(t*f[None,:,None]*mu)).sum(2)      # 4 x d table of one-dimensional integrals
    def U(t): return np.prod(tab(t)[0])
    Eb=-ss*f-2*pt[0]*(KKf@f)-NNf@f
    def integrand(t,first):
        T4=tab(t); q0=np.prod(T4[0]); r1,r2,r3=T4[1]/T4[0],T4[2]/T4[0],T4[3]/T4[0]
        mom=q0*r1
        if first: return float((mom*(-ss*f)).sum())
        C=2*pt[0]*KKf+NNf; dual=np.outer(r1,r2); np.fill_diagonal(dual,r3)
        return float((C*dual).sum()*q0/t+(mom*Eb).sum())
    I1=sum(wq*integrand(tq,True) for tq,wq in zip(t0/2*(1+gx),gw*t0/2))
    I2=sum(wq*integrand(tq,False) for tq,wq in zip((H+t0)/2+(H-t0)/2*gx,gw*(H-t0)/2))
    say("(c) identity (A) at a random point: lhs",-ss,"rhs",-ss*U(H)-I1-I2)
# ---------- (d) Lemma 6.2: Law from clusters (1/2;1/2), (1;1/2,1/2) and mirror, all rates t*mu
from math import lgamma,exp,log
def poi(l,n): return np.array([exp(-l+j*log(l)-lgamma(j+1)) for j in range(n)])
def law(t,mus,Nm):
    M=[np.zeros((Nm,Nm))]; M[0][0,0]=1.
    for j in range(1,3*Nm):
        q=M[-1]; n=q/4; n=n.copy(); n[1:]+=q[:-1]/2; n[:,1:]+=q[:,:-1]/4; M.append(n)
    a,b1,c1=[poi(t*m,Nm) for m in mus]; L=np.zeros((Nm,)*4)
    hi=lambda p:np.nonzero(p>1e-13)[0]
    for i in hi(a):
        for j in hi(b1):
            for k in hi(c1):
                p=np.zeros((Nm,Nm)); p[:,j:]=M[i+2*k][:,:Nm-j]
                q=np.zeros((Nm,Nm)); q[:,k:]=M[i+2*j][:,:Nm-k]
                L+=a[i]*b1[j]*c1[k]*p[:,:,None,None]*q[None,None]
    return L
def sh(L,ax):
    o=np.zeros_like(L); I=[slice(None)]*4; K=[slice(None)]*4; I[ax]=slice(1,None); K[ax]=slice(None,-1); o[tuple(I)]=L[tuple(K)]; return o
def apply(name,L):
    d=lambda A,ax:sh(A,ax)-A          # multiplication by (mark - 1)
    sgl=lambda A:d(A,0); rr=lambda A:d(A,1)-2*d(A,0); sgp=lambda A:d(d(A,1),3)
    if name=="sig sig'": return sgp(L)
    if name=="e": return 2*sgl(sgl(L)+d(L,2))-sgp(L)/2
    if name=="s r (deg 2)": return sgl(rr(L))
    if name=="sig^2 sig'": return d(sgp(L),1)
LW={t:law(t,(1.2,1.1,1.05),26 if t<=4 else 34) for t in (1,2,4,6)}
for name,deg in (("sig sig'",2),("e",2),("s r (deg 2)",2),("sig^2 sig'",3)):
    out=[]
    for t in (1,2,4,6):
        L=LW[t]; q=apply(name,L); m=L>1e-200
        out.append((t,round(float((q[m]**2/L[m]).sum()*t**deg),4),round(float(1-L.sum()),7)))
    say("(d)",name,"  (t, chi^2 * t^deg, lost mass):",out)
say("ALL DONE")
