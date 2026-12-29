"""Finite checks for PROOFS.md (exact enumeration, n <= 5). Run: python check.py"""
import itertools, random
from collections import defaultdict
from math import comb
from ltf import ltfs
pc=lambda v: bin(v).count('1')
T={n:defaultdict(set) for n in range(1,6)}
for n in T:
    for f in ltfs(n): T[n][pc(f)].add(f)

# Section 1: small counts, symmetry, half-full = |T(n-1)|
for n in range(3,6):
    N=1<<n; c=lambda M: len(T[n][M])
    assert [c(1),c(2),c(3),c(4)]==[N, n*N//2, comb(n,2)*N, comb(n,2)*N//4+comb(n,3)*N]
    assert all(c(M)==c(N-M)>0 for M in range(N+1))
    assert c(N//2)==len(ltfs(n-1)) and len(ltfs(n))>=(N//2+1)*len(ltfs(n-1))
    assert all((c(M)==comb(N,M))==(min(M,N-M)<=1) for M in range(N+1))
# Theorem 1 upper bound
for n in T:
    tot=0
    for M in range(1,2**n+1):
        tot+=len(T[n][M]); assert tot<=2*(2*(n+1)**4*M)**n

# Theorem 3: VC dimension
def shattered(F,S):
    m=sum(1<<x for x in S)
    return len({f&m for f in F})==1<<len(S)
def vc(F,n):   # the classes are invariant under translations of the cube, so 0 in S
    k=0
    while any(shattered(F,(0,)+S) for S in itertools.combinations(range(1,1<<n),k)): k+=1
    return k
def formula(n,M): return min(n, M if M<=3 else M-1)
for n in range(1,5):
    N=1<<n; low=set()
    for M in range(1,N+1):
        low|=T[n][M]; F=low|T[n][0]
        assert vc(F,n)==(formula(n,M) if M<=N//2 else n+1),(n,M)
        if M<N: assert vc(T[n][M],n)==formula(n,min(M,N-M)),(n,M)
for M in (3,4,5): assert vc(T[5][M],5)==formula(5,M)
S=[1<<i for i in range(5)]
for M in range(6,27): assert shattered(T[5][M],S)

# Section 4: swaps {R+x, R+y}, by distance
def swapdist(n,M):
    F=T[n][M]; out=set()
    for f in F:
        if not f&1: continue           # x=0 by translation
        for y in range(1,1<<n):
            if not f>>y&1 and (f^1^(1<<y)) in F: out.add(pc(y))
    return out
for n in range(2,6):
    N=1<<n
    for M in range(1,N):
        sd=swapdist(n,M); m=min(M,N-M)
        assert (1 in sd)==(M%2==1)
        for d in range(2,n+1):
            if 2**(d-1)<=m and (d==n or M!=N//2): assert d in sd,(n,M,d)
            if d in sd and m>=2: assert m>=2**(d-2)+1
            if M==N//2: assert (d in sd)==(d==n)
# discriminant dimension by exhaustion, n<=4
def disc(n,M):
    N=1<<n; bad=bytearray(1<<N); best=0
    for f,g in itertools.combinations(T[n][M],2): bad[f^g]=1
    for U in range(1<<N):
        if not bad[U]:
            v=U
            while v:
                l=v&-v
                if bad[U^l]: bad[U]=1; break
                v^=l
        if not bad[U]: best=max(best,pc(U))
    return N-best
for n in (3,4):
    N=1<<n; row=[disc(n,M) for M in range(1,N)]
    print("n",n,"D(T_M), M=1..:",row)
    assert row[N//2-1]==N//2
    for M in range(N//4,N//2):
        if M%2==0: assert row[M-1]==N-2
        else: assert row[M-1] in (N-1,N-2)

# pattern vector of Lemma 5: exactly 2^s-1 positives, zeros 0,q1,q2
for s in range(1,8):
    b=[2**i for i in range(s)]; v=[-sum(b)]+b+[-sum(b)]
    val=[sum(a for a,t in zip(v,q) if t) for q in itertools.product((0,1),repeat=s+2)]
    assert sum(x>0 for x in val)==2**s-1 and val.count(0)==3
# container lemma, random weights
random.seed(1)
for _ in range(300):
    n=random.randint(2,9); w=[random.choice([random.random(),random.random()**4,2*random.random()]) for _ in range(n)]
    wt=[int(n*n*a)/(n*n) if a<=1 else 2 for a in w]; f=g=0
    for x in itertools.product((0,1),repeat=n):
        a=sum(p*q for p,q in zip(w,x))<=1; b=sum(p*q for p,q in zip(wt,x))<=1+1e-12
        assert b or not a; f+=a; g+=b
    assert g<=f*(n+1)**2
# lifting (Lemma 4) for n0=4, R=1, s=1, n=5: all 2^4 patterns on {e_i} x {0} at every M in [10,22]
for M in range(10,23): assert shattered(T[5][M],[1,2,4,8])
print("all checks passed")
