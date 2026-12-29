"""Item-by-item check of the README (exact integers, copy rule enforced): the family of Theorem 1 and the explicit 102-item list."""
from fractions import Fraction as Fr
def ffk(L,S,k):
    room=[];has=[];cnt=[]
    for c in range(k):
        for i,s in enumerate(L):
            for j in range(len(room)):
                if room[j]>=s and i not in has[j]: break
            else: j=len(room);room.append(S);has.append(set())
            room[j]-=s;has[j].add(i)
        cnt.append(len(room))
    return cnt
def params(h,r,A):
    q=2**h;S=3*A;a=[19]
    while len(a)<r:a.append(a[-1]*(a[-1]-1)+1)
    a=a[:r];s=(A+2*q-2)//3+1;v=[S//b+1 for b in a];y0=A+2*q-1;z=S-y0-s-sum(v)
    ok=2*z>S and all((b-1)*w<=S for b,w in zip(a,v)) and 2*(q+s)<=A and A>4*q
    return q,S,a,s,v,z,ok
def fam(h,r,N,A=None):
    if A is None:
        A=1
        while not params(h,r,A)[-1]:A+=1
    q,S,a,s,v,z,ok=params(h,r,A);assert ok
    x=[A-q+2**i for i in range(h+1)];y=[A+2*q-2**i for i in range(h+1)]
    assert N%2==0 and all(N%(b-1)==0 for b in a) and (2*N)%(3*q)==0 and N%2**(h-1)==0
    L=[]
    for w in reversed(v):L+=[w]*N
    L+=[x[0],s]*N+[y[0],x[0]]*N
    pats=[([y[0],z,s]+v,N)]
    for i in range(1,h+1):
        L+=[y[i],x[i]]*(N>>(i-1));pats.append(([x[i-1]]*2+[y[i]],N>>(i-1)))
    L+=[z]*N;pats.append(([x[h]]*3,2*N//(3*q)))
    c=[]
    for p,w in pats:
        assert sum(p)==S;c+=p*w
    assert sorted(c)==sorted(L)   # perfect packing: OPT(D^k)=k*m
    return L,S,sum(w for p,w in pats),q,Fr(1,2)+sum(Fr(1,b-1) for b in a)
for h,r,N,k in [(1,1,18,5),(2,1,36,5),(3,1,72,5),(4,1,72,4),(5,1,144,3),(1,2,342,2)]:
    L,S,m,q,c=fam(h,r,N);C=ffk(L,S,k)
    for j in range(1,k+1):assert C[j-1]==j*(4*N-Fr(2*N,q))+c*N
    print('h',h,'r',r,'N',N,'items',len(L),'S',S,'per-copy OPT',m,[f'{C[j]}/{(j+1)*m}={C[j]/((j+1)*m):.5f}' for j in range(k)])
# explicit list with 102 items, k=3
P=[([240,97,338],12),([218,218,239],12),([219,219,237],6),([221,221,233],3),([225]*3,1)]
D=[97]*12+[218]*12+[240,218]*12+[239,219]*12+[237,221]*6+[233,225]*3+[338]*12
assert all(sum(p)==675 for p,_ in P) and sorted(sum((p*w for p,w in P),[]))==sorted(D)
print('102-item list',len(D),ffk(D,675,4),'OPT per copy',sum(w for _,w in P))
