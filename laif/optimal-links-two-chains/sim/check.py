"""Brute-force check of the statements in PROOF.md (all sets S). Exits by assert on a violation."""
import itertools as it, math, numpy as np, mpmath as mp
def lap(n,ring=False):
    L=np.zeros((n,n))
    for i in range(n if ring else n-1):
        j=(i+1)%n; L[i,i]+=1;L[j,j]+=1;L[i,j]-=1;L[j,i]-=1
    return L
def spec(n,k,d,ring=False):
    Ss=np.array(list(it.combinations(range(n),k)))
    A=np.repeat(lap(n,ring)[None],len(Ss),0)
    for c in range(k): A[np.arange(len(Ss)),Ss[:,c],Ss[:,c]]+=2*d
    e=np.linalg.eigvalsh(A); return Ss+1,e[:,0],e[:,-1]
def low(n,S,d,ring=False):
    """Lowest eigenvalue to about 60 digits: inverse iteration from just below the double value."""
    mp.mp.dps=80; A=mp.matrix(lap(n,ring).tolist())
    for j in S: A[j-1,j-1]+=2*mp.mpf(str(d))
    e=np.linalg.eigvalsh(np.array(A.tolist(),float))[0]; x=mp.mpf(float(e))-mp.mpf(10)**-7
    for _ in range(4):
        B=(A-x*mp.eye(n))**-1; u=mp.matrix([1]*n)
        for _ in range(12): u=B*u; u/=mp.norm(u)
        x=(u.T*A*u)[0]-mp.mpf(10)**-30
    assert abs(x-e)<1e-8
    return x
def argmax(n,S,mu,d,ring=False):
    """Set of maximisers: near ties in double precision are re-decided with 80 digits."""
    c=[tuple(map(int,s)) for s in S[mu>mu.max()-1e-9]]
    if len(c)==1: return set(c)
    v=[low(n,s,d,ring) for s in c]
    return {s for s,x in zip(c,v) if x>max(v)-mp.mpf(10)**-45}
def pattern(n,k):
    ch=[]
    for i in range(1,k+1):
        p=(2*i-1)*n; q=2*k
        ch.append((p//q,p//q+1) if p%q==0 else (p//q+1,))
    return {tuple(x) for x in it.product(*ch)}
def root(rho,d):
    a,b=1e-12,min(math.pi/rho,math.pi)*(1-1e-15)
    for _ in range(200):
        m=(a+b)/2
        if math.atan(d/math.sin(m))>m*rho/2:a=m
        else:b=m
    return a
def main():
    cnt=0; val={}; viol=0
    for n in range(2,13):
        for k in range(1,n):
            for d in (.05,1.,20.):
                S,mu,_=spec(n,k,d); M=mu.max(); cnt+=len(S)
                best=argmax(n,S,mu,d)
                assert best==pattern(n,k),(n,k,d,best,pattern(n,k))
                B=2-2*math.cos(root(n/k,d)); assert M<=B+1e-9
                assert (abs(M-B)<1e-9)==(n%k==0 and (n//k)%2==1),(n,k,d,M-B)
                g=math.gcd(n,k); key=(n//g,k//g,d)
                assert abs(val.setdefault(key,M)-M)<1e-9
    ks=sorted(val,key=lambda t:(t[2],t[0]/t[1]))
    for x,y in zip(ks,ks[1:]):
        if x[2]==y[2]:
            if val[x]-val[y]>1e-9: continue
            f=lambda t: low(t[0],min(pattern(t[0],t[1])),t[2])
            assert f(x)>f(y),(x,y)
            print("strict decrease decided with 80 digits",x,y,mp.nstr(f(x)-f(y),5))
    print("path: optimal sets, bound, equality, ratio law, monotonicity ok;",cnt,"matrices")
    cnt=0
    for N in range(3,13):
        for k in range(1,N):
            bal=tuple(sorted(-(-i*N//k)%N for i in range(k)))
            rot={tuple(sorted((x+s)%N+1 for x in bal)) for s in range(N)}
            for d in (.05,1.,20.):
                S,mu,_=spec(N,k,d,True);cnt+=len(S)
                assert argmax(N,S,mu,d,True)==rot,(N,k,d)
    print("ring: optimal sets = rotations of balanced set;",cnt,"matrices")
    for n in range(3,41):   # two links: threshold of saturation
        D={0:math.tan(math.pi/n),2:math.sin(math.pi/n)}.get(n%4,2*math.sin(math.pi/2/n))
        nu=2-2*math.cos(math.pi/n)
        for f,s in ((1-1e-6,-1),(1+1e-6,1)):
            assert s*(spec(n,2,D*f)[1].max()-nu)>0,(n,)
    for n in range(3,13):   # chain against ring with the same n, k: equal iff n/gcd is odd
        for k in range(1,n):
            c=spec(n,k,1.)[1].max(); r=spec(n,k,1.,True)[1].max(); odd=n//math.gcd(n,k)%2==1
            if abs(c-r)>1e-9: assert c<r and not odd,(n,k)
            elif not odd:     # tiny difference
                bal=[-(-i*n//k)%n+1 for i in range(k)]
                assert low(n,min(pattern(n,k)),1.)<low(n,bal,1.,True)-mp.mpf(10)**-40,(n,k)
    print("chain value = ring value iff n/gcd(n,k) odd: ok")
    for d in (.01,.1):      # three layers coupled as a chain, n = 3, one linked node: end beats centre in the ratio
        K=lap(3)*d; q=[]
        for j in (0,1):
            P=np.zeros((3,3));P[j,j]=1
            e=np.linalg.eigvalsh(np.kron(np.eye(3),lap(3))+np.kron(K,P)); q.append(e[-1]/e[1])
        assert q[0]<q[1]; print("three layers, ratio end/centre:",d,q)
    print("two-link thresholds ok n=3..40")
    print("ratio lambda_N/lambda_2, n/k odd: smallest d on grid where centres lose; saturation d")
    for n,k in ((3,1),(5,1),(7,1),(9,1),(11,1),(6,2),(10,2),(14,2),(9,3),(12,4)):
        nu=2-2*math.cos(math.pi/n); c=next(iter(pattern(n,k))); lose=None; bestS=None
        for d in np.geomspace(1e-3,1e3,121):
            S,mu,top=spec(n,k,d); r=top/np.minimum(mu,nu)
            i=[tuple(map(int,s)) for s in S].index(c)
            if r[i]>r.min()*(1+1e-10): lose=d;bestS=S[r.argmin()].tolist();break
        print(n,k,"centres",c,"lose at",lose,bestS,"d_sat",math.sin(math.pi/n)*math.tan(math.pi/2/k) if k>1 else "inf")
    print("range of d where lambda_2-optimal set stays unique (n/k odd): first other set saturates")
    for n,k in ((6,2),(10,2),(14,2),(9,3),(12,4)):
        nu=2-2*math.cos(math.pi/n);a,b=1e-3,1e3
        for _ in range(45):
            m=math.sqrt(a*b)
            if (spec(n,k,m)[1]>=nu).sum()>1:b=m
            else:a=m
        print(n,k,"D_k",math.sin(math.pi/n)*math.tan(math.pi/2/k),"second",a)
main()
