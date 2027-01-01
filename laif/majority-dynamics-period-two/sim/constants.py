"""Exact rational checks of the constants in proofs/PROOFS.md (Sections 5 and 6)."""
from fractions import Fraction as F
from math import comb
from itertools import product
import sys
def h(b,thr):
    out=[]
    for k in range(b+1):
        n=b-k; u={}
        for i in range(n+1): u[abs(2*i-n)]=u.get(abs(2*i-n),0)+comb(n,i)
        # tail[x]=#(|V|>=x)
        pv={}
        for i in range(k+1): pv[abs(2*i-k)]=pv.get(abs(2*i-k),0)+comb(k,i)
        tail=[0]*(b+thr+3)
        for x in range(b+thr+1,-1,-1): tail[x]=tail[x+1]+pv.get(x,0)
        out.append(sum(c*tail[a+thr] for a,c in u.items()))
    return out                       # times 2^-b
def mono(hh):
    a=hh[:]
    for k in range(len(a)-2,-1,-1): a[k]=min(a[k],a[k+1])
    return a
def G(a,b,p):                       # exact E a(Bin(b,p))
    P,Q=p.numerator,p.denominator; 
    return F(sum(comb(b,k)*P**k*(Q-P)**(b-k)*a[k] for k in range(b+1)),Q**b*2**b)
def down(x,q=10**5): return F(x.numerator*q//x.denominator,q)
def brute(b,thr,p):
    tot=F(0)
    for e in product((-1,1),repeat=2*b):
        S,T=sum(e[:b]),sum(e[b:]); k=sum(x!=y for x,y in zip(e[:b],e[b:]))
        if (S>=thr and T<=-thr) or (S<=-thr and T>=thr): tot+=(p/2)**k*((1-p)/2)**(b-k)
    return tot
def f1(b):
    """exact P(D(1)!=D(3)) = P(S'!=0, sgn S' != sgn(T+W)), T sum of 3b signs, W of 5, S'=sum_i sgn(sum4_i+sum3_i)"""
    st={}                                   # joint law of (c_i, C_i(2)), out of 2^7
    for i in range(4):
        for j in range(5):
            c=2*i-3; e=2*j-4; z=1 if c+e>0 else -1
            st[c,z]=st.get((c,z),0)+comb(3,i)*comb(4,j)
    cur={(2*i-5,0):comb(5,i) for i in range(6)}
    for _ in range(b):
        new={}
        for (t,s),w in cur.items():
            for (c,z),q in st.items():
                new[t+c,s+z]=new.get((t+c,s+z),0)+w*q
        cur=new
    assert sum(cur.values())==2**(7*b+5)
    return F(sum(w for (t,s),w in cur.items() if t*s<0),2**(7*b+5))
if __name__=="__main__":
    for b in (4,6):                                  # formula for the joint law against enumeration
        for thr in (2,4):
            H=h(b,thr); assert sum(comb(b,k)*F(1,3)**k*F(2,3)**(b-k)*F(H[k],2**b) for k in range(b+1))==brute(b,thr,F(1,3))
    for b,claim in ((400,F(3,20)),(800,F(13,50))):   # cluster sizes (1,3,2): iterate q <- floor(G(q)) from G(1/4)
        a=mono(h(b,4)); q=down(G(a,b,F(1,4)),1000)
        for _ in range(300):
            r=down(G(a,b,q),1000)
            if r==q: break
            q=r
        assert G(a,b,q)>=q>=claim
        print("b",b,"max degree",b+3,"q",float(q),"bound 2q",float(2*q))
    a=mono(h(42,2)); q=F(10671,100000)               # cluster sizes (3,5,4)
    assert G(a,42,q)>=q and f1(42)>=q
    print("b 42 max degree 131: f(1) =",float(f1(42)),"q",float(q))
