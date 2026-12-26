# Part A: rigorous (mpmath interval / sympy exact). Part B: random sanity tests, no proof value.
import numpy as np, sympy as sp
from mpmath import iv
iv.dps=30
I=lambda a,b=None: iv.mpf([a,a if b is None else b])
R=lambda a,b: iv.mpf(a)/b
def ok(n,c,v=''): print('OK ' if c else 'FAIL',n,v); assert c,n
ps=iv.log(3)/iv.log(2)-1; b0=R(48,100); r2=iv.sqrt(2)
pw=lambda x,p: iv.exp(p*iv.log(x))
# A1..A3 endpoints of concave functions
v=2*pw(2-r2*b0,ps)+pw(b0,ps)-3; ok('A1 2(2-sqrt2 b)^p+b^p>3 at b=.48,p=p*',v.a>0,v)
v=2*pw(2-r2/2,R(1,2))+pw(R(1,2),R(1,2))-2*r2; ok('A2 same at b=1/2,p=1/2, minus 2sqrt2',v.a>0,v)
c=3-2*pw(b0,ps); s1=c*c; ok('A3 sigma1 bound c^2<3, so 2 sigma1-2<4',s1.b<3,s1)
# A4 psi(a)=2a^p+((3-a^2)/(2a))^p>3 on (1,a0], p=p*
a0=iv.sqrt(3+b0*b0)-b0; p=ps
g=lambda a:(3-a*a)/(2*a)
def d2(a):
    G=g(a);G1=-R(3,2)/(a*a)-R(1,2);G2=3/(a*a*a)
    return 2*p*(p-1)*pw(a,p-2)+p*(p-1)*pw(G,p-2)*G1*G1+p*pw(G,p-1)*G2
n=2000; hi=a0.b; w=(hi-1)/n; m=0
while d2(iv.mpf([1+m*w,1+(m+1)*w])).a>0: m+=1
ok('A4a psi convex from 1 to',m>0,1+m*w)
def cover(lo,hi,f,depth=0):
    x=iv.mpf([lo,hi])
    if f(x).a>0: return 1
    assert depth<40,(lo,hi)
    mid=(lo+hi)/2; return cover(lo,mid,f,depth+1)+cover(mid,hi,f,depth+1)
k=cover((1+m*w).a if hasattr(1+m*w,'a') else 1+m*w,hi,lambda a:2*pw(a,p)+pw(g(a),p)-3)
ok('A4b psi>3 on the rest, boxes',True,k)
# A5 H(s,p)>0 on [2,2.9]x[1/2,p*]
def H(s,q):
    S=2*3/(iv.sqrt(s*s+3)+s)          # = 2(sqrt(s^2+3)-s)
    lo=max((S-b0).a,b0.a)             # sigma2 >= max(S-b0,b0)
    return pw(s,q)+pw(b0,q)+pw(iv.mpf([lo,max(lo,(S-b0).b)]),q)-2*pw(iv.mpf(2),q)
N=0; st=[(iv.mpf(2),iv.mpf(29)/10,iv.mpf(1)/2,ps)]
st=[(iv.mpf(2).a,(iv.mpf(29)/10).b,iv.mpf(.5).a,ps.b)]
while st:
    a,b,c_,d=st.pop(); N+=1; assert N<200000
    if H(iv.mpf([a,b]),iv.mpf([c_,d])).a>0: continue
    x=(a+b)/2;y=(c_+d)/2
    x=x.a if hasattr(x,'a') else x; y=y.a if hasattr(y,'a') else y
    st+=[(a,x,c_,y),(x,b,c_,y),(a,x,y,d),(x,b,y,d)]
ok('A5 H>0, boxes',True,N)
# A6 E2 identity
M=sp.Matrix(4,4,lambda i,j:0 if i==j else sp.Symbol(f'm{i}{j}')); J=sp.eye(4)-sp.ones(4)/4; Z=J*(sp.eye(4)-M)
E2=(Z.trace()**2-(Z*Z).trace())/2
tgt=3+sum(M)/2-(M*M).trace()/2+sum(sum(M[:,c])*sum(M[c,:]) for c in range(4))/4
ok('A6 E2 identity',sp.expand(E2-tgt)==0)
# A7 K=5 exact matrix
e=sp.eye(5); Z=sp.zeros(5)
for i,j in((0,4),(1,3)): Z+=(e[:,i]-e[:,j])*(e[:,i]-e[:,j]).T
Z+=(e[:,2]-sp.ones(5,1)/5)*e[:,2].T
ok('A7 K=5 feasible',all(Z[c,c]-Z[k,c]>=1 for c in range(5) for k in range(5) if k!=c),(Z*5).tolist())
x=sp.Symbol('x'); ok('A7 charpoly Z^TZ',sp.factor((Z.T*Z).charpoly(x).as_expr()-x**2*(x-4)**2*(x-sp.Rational(4,5)))==0)
v=2*r2+iv.sqrt(iv.sqrt(R(4,5))); pen=2*iv.sqrt((5+iv.sqrt(5))/2); ok('A7 value<pentagon<simplex 4',v.b<pen.a and pen.b<4,(v,pen))
# A8 crossovers, finite cases
def pair(K,p): return (K//2)*pw(iv.mpf(2),p)+(pw(R(K-1,K),p/2) if K%2 else 0)
def poly(K,p): return 2*pw(K/(4*iv.sin(iv.pi/K)**2),p)
for K in range(4,41):
    row=''
    for L in range(1,9):
        q=R(2,L+1); vals=[('S',iv.mpf(K-1)),('P',pair(K,q)),('G',poly(K,q))]
        vals.sort(key=lambda t:t[1].mid); tie=vals[0][1].b>=vals[1][1].a; row+=vals[0][0]+('=' if tie else ' ')
    want={4:'S S P=P=P=P=P=P=',5:'S S P G G G G G ',6:'S P P P G G G G ',7:'S P P G G G G G '}.get(K,'S P P P G G G G ')
    assert row.replace('G=','P=')==want,(K,row)
    if K<14 or K%10==0: print('  K',K,'L=1..8 best of simplex/pairs/polygon:',row)
# Part B
rng=np.random.default_rng(3)
def sv(K,M): return np.linalg.svd((np.eye(K)-1/K)@(np.eye(K)-M),compute_uv=False)
P=np.eye(4)[[1,0,3,2]]; w1=w2=w3=9;n1=0
for _ in range(200000):
    M=rng.exponential(1,(4,4))*(rng.random((4,4))<rng.random())*rng.choice([.01,.1,.5,1])+rng.choice([0,1,1])*P*rng.uniform(.3,1.5)
    np.fill_diagonal(M,0); s=sv(4,M); b=s[2]
    if b<.5: n1+=1; w1=min(w1,np.sqrt(s[0]*s[1])-2+2**.5*b)
    for q in(.2,.5,.585,2/3,1): w2=min(w2,(s[:3]**q).sum()-min(3,2**(1+q)))
    M=rng.exponential(1,(3,3))*(rng.random((3,3))<rng.random())*rng.choice([.1,1]);np.fill_diagonal(M,0);s=sv(3,M);w3=min(w3,s[0]*s[1]-1)
print('B min slack: Lemma 2 %.2e (%d cases with s3<1/2), Theorem 1 %.2e, K=3 %.2e'%(w1,n1,w2,w3)); assert min(w1,w2,w3)>-1e-9
