"""Exact rational checks for PROOF.md (step lemma 2.4) and PROOF5.md (Lemma A1, A3). Run: python check_potentials.py"""
from fractions import Fraction as Q
import random
random.seed(1)
G=lambda m:m*(m+1)//2
def integ(cuts,fun):  # piecewise-constant integral over [cuts[i],cuts[i+1])
    c=sorted(set(cuts)); return sum((b-a)*fun(a) for a,b in zip(c,c[1:]))
# --- PROOF5, Lemma A1 on random full states (any job, any z), with the true DeltaZ computed from scratch
def params(eta,U1,n):
    c=5-4*eta; a={U1:Q(3,2)-eta/4}
    for U in range(U1+1,n+1): a[U]=a[U-1]+eta/U
    p={U:1/(2*a[U]-2+2*eta) for U in a}; th={U:c*(1-p[U]) for U in a}
    return c,a,p,th
def Zval(A,c,a,th,un,fi):
    U=len(un); cuts=[Q(0)]+un+fi
    def f(u):
        N=sum(l>u for l in un);F=sum(l>u for l in fi)
        return -c*G(N+F)+a[U]*N*N-N*U+5*N-th[U]*(U-N)*F
    return A+integ(cuts,f)
eta=Q(1,2); U1=36            # U1>=18/eta; the lemma itself needs only eta<=1 and U1>=18/eta
c,a,p,th=params(eta,U1,60); worst=None
for t in range(1500):
    U=random.randint(U1+1,60); k=random.choice([1,3,30]); r=lambda:Q(random.randint(k,10*k),k)
    un=[r() for _ in range(U)]; fi=[r() for _ in range(random.choice([0,3,40]))]
    if t%3==0: un=[Q(1)*(1+Q(i,U)) for i in range(U)]
    j=random.randrange(U) if t%2 else un.index(min(un)); y=un[j]; z=y+random.choice([Q(1,50),r(),20*r()])
    Z0=Zval(Q(0),c,a,th,un,fi); rest=un[:j]+un[j+1:]
    fail=Zval(U*z,c,a,th,rest+[z],fi)-Z0; fin=Zval(U*y,c,a,th,rest,fi+[y])-Z0
    s=(1-p[U])*fail+p[U]*fin; assert s>=0; worst=s if worst is None else min(worst,s)
print("Lemma A1: ok, smallest value",float(worst))
# pointwise check of the three integrand ranges over all N,U and several F, for the real parameter range of eta
for eta in (Q(1,10),Q(1,3)):
    U1=int(18/eta)+1; c=5-4*eta
    for frac in range(0,9):                          # sample a_U over its whole range [3/2-eta/4, 1+c/2]
        au=Q(3,2)-eta/4+frac*(1+c/2-Q(3,2)+eta/4)/8
        for U in (U1+1,U1+57):
            am=au-eta/U
            if am<Q(3,2)-eta/4: am,au=au,au+eta/U
            aa={U:au,U-1:am}; pp={V:1/(2*aa[V]-2+2*eta) for V in aa}; tt={V:c*(1-pp[V]) for V in aa}
            ph=lambda N,F,V:aa[V]*N*N-N*V+5*N-tt[V]*(V-N)*F
            for N in range(U+1):
                for F in (0,1,7,1000):
                    if N>=1: assert U+pp[U]*(ph(N-1,F+1,U-1)-ph(N,F,U))>=0
                    if N<=U-1:
                        E2=ph(N,F,U-1)-ph(N,F,U); assert E2>=0
                        assert (1-pp[U])*(U-c*(N+F+1)+ph(N+1,F,U)-ph(N,F,U))+pp[U]*E2>=0
    a1=Q(3,2)-eta/4
    for N in range(U1+1): assert a1*N*N-N*U1+5*N<=G(N)
print("Lemma A1 pointwise and Lemma A3: ok")
# --- PROOF.md, step lemma 2.4: exact, random states, beta, R<R_n
def Rn(n,b): return n*b**n/((b-1)*sum((n-i)*b**i for i in range(n)))
for t in range(3000):
    n=random.randint(4,9); R=min(Rn(n,1+Q(i,20)) for i in range(1,80))*Q(random.randint(80,99),100)
    b=1+Q(random.randint(0,60),20); ph=[Q(0)]
    for m in range(n): ph.append(b*ph[m]+n-R*(m+1))
    et=min(Q(n),(b-1)*ph[n]+n); assert et>0
    l=[Q(random.randint(4,60),4) for _ in range(n)]
    f=lambda l:sum((i+1)*x for i,x in enumerate(sorted(l,reverse=True)))
    V=lambda l:integ([Q(0)]+l,lambda u:ph[sum(x>u for x in l)])
    S=Q(random.randint(0,40)); j=random.randrange(n); y=l[j]; z=y+Q(random.randint(1,200),8); l2=l[:j]+l[j+1:]+[z]
    Z=S+V(l)
    if Z>0:                       # force Z<=0 when possible: S=0
        S=Q(0); Z=V(l)
    Z2=S+R*(f(l2)-f(l))-n*z+V(l2)
    assert Z2<=b*Z-et*y or Z2<=Z-et*y
print("step lemma 2.4: ok"); print("R_n:",{n:round(float(1+min(Rn(n,1+k/4000) for k in range(1,16000))),4) for n in (4,5,6,8,12)})
