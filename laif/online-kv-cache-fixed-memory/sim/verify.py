# checks the workload inequalities, riding patterns and the M = 4 policy of the README
import sys,random,time
from fractions import Fraction as F
from functools import lru_cache
import itertools
def feas(st,M): return all(sum(v+d for v,r in st if r>d)<=M for d in range(max([r for _,r in st],default=0)))
def maxweight(M,types,w,LM):
    """best[L]=max total weight of jobs of given types run entirely inside a window of L rounds"""
    cur={():F(0)};best=[F(0)]
    memo={}
    def succ(st):
        if st in memo:return memo[st]
        out={};stack=[(st,F(0),0)]
        while stack:
            s,g,i=stack.pop()
            nx=tuple(sorted((v+1,r-1) for v,r in s if r>1))
            if out.get(nx,-1)<g: out[nx]=g
            for k in range(i,len(types)):
                t=tuple(sorted(s+((types[k][0]+1,types[k][1]),)))
                if feas(t,M): stack.append((t,g+w[k],k))
        memo[st]=out;return out
    for L in range(LM):
        n={}
        for s,g in cur.items():
            for t,h in succ(s).items():
                if n.get(t,-1)<g+h:n[t]=g+h
        cur=n;best.append(cur[()])
    return best
def chk(name,M,types,w,bound,LM=40):
    b=maxweight(M,types,w,LM);ok=all(b[L]<=bound(L) for L in range(LM+1))
    print('OK ' if ok else 'BAD',name,'M',M,'max at L=%d:'%LM,b[LM],'bound',bound(LM),flush=True);assert ok
def pattern(name,M,per,starts,reps=6):
    """starts: list of (round in period,(s,o)); steady-state loads"""
    load=[0]*(per*(reps+3))
    for r in range(reps):
        for t,(s,o) in starts:
            for i in range(o): load[r*per+t+i]+=s+i+1
    assert max(load)<=M,(name,load);print('OK  pattern',name,'M',M,'peak',max(load))
H=F(1,2);X=(1,2);Y=(1,3)
chk('X+H<=L',6,[X,(3,1)],[1,1],lambda L:L);chk('2D+H<=L',6,[(2,2),(3,1)],[2,1],lambda L:L);chk('X+4R<=L',6,[X,(2,4)],[1,4],lambda L:L)
pattern('X rides D',6,2,[(0,(2,2)),(1,X)]);pattern('H rides XR',6,5,[(0,X),(1,(2,4)),(0,(3,1))]);pattern('X chain',6,1,[(0,X)])
chk('X+Q<=4L/3+2',7,[X,(4,1)],[1,1],lambda L:F(4*L,3)+2);chk('5V+Q<=L',7,[(2,5),(4,1)],[5,1],lambda L:L);chk('X<=L',7,[X],[1],lambda L:L)
pattern('X rides V',7,5,[(0,(2,5)),(0,X)]);pattern('Q rides X-stream',7,3,[(0,X),(1,X),(1,X),(0,(4,1))]);pattern('X chain',7,1,[(0,X)])
chk('3Y/2+Q<=4L/3',8,[Y,(5,1)],[F(3,2),1],lambda L:F(4*L,3));chk('4V+Q<=L',8,[(2,4),(5,1)],[4,1],lambda L:L);chk('3Y/2<=L',8,[Y],[F(3,2)],lambda L:L)
pattern('Y rides V',8,4,[(0,(2,4)),(3,Y)]);pattern('Q rides Y-stream',8,6,[(0,Y),(1,Y),(3,Y),(3,Y),(0,(5,1))]);pattern('Y chain',8,3,[(0,Y),(1,Y)])
for M in (9,10,11,13,16):
    chk('6V+Q/M<=L',M,[(M-6,6),Y],[6,F(1,M)],lambda L:L,20);chk('U+P/M<=L',M,[(M-5,1),(4,1)],[1,F(1,M)],lambda L:L,20)
    pattern('P rides V',M,6,[(0,(M-6,6)),(0,(4,1))]);pattern('Q rides U',M,3,[(0,(M-5,1)),(1,(M-5,1)),(2,(M-5,1)),(0,Y)]);pattern('Y chain',M,1,[(0,Y)])
    # P/Q burst: with p started = m L - d, y <= L/3 + dM/2  <=> y + (M/2) p <= L/3 + (M/2) m L
    m=M//5
    if M<=11: chk('burst',M,[(4,1),Y],[F(M,2),1],lambda L:F(L,3)+F(M,2)*m*L,20)
# M=4 policy against exact OPT, with the round-wise workload inequalities on all optimal-independent grounds
A=(1,1)
def policy4(inst):
    t=0;i=0;pend=[];C=0;inst=sorted(inst);tot=0
    while i<len(inst) or pend:
        while i<len(inst) and inst[i][0]<=t: pend.append(inst[i]);i+=1
        if not pend: t=inst[i][0];continue
        D=[j for j in pend if j[1][0]>=2];B=[j for j in pend if j[1][0]==1 and j[1][1]>=2];a=[j for j in pend if j[1]==A]
        if D: S=[D[0]]
        elif B: S=[max(B,key=lambda j:j[1][1])]+a[:1]
        else: S=a[:2]
        for j in S: pend.remove(j);tot+=t+j[1][1]-j[0]
        t+=max(j[1][1] for j in S)
    return tot
T4=[(s,o) for s in range(1,4) for o in range(1,5-s)]
def opt4(inst):
    inst=tuple(sorted(inst))
    @lru_cache(None)
    def g(t,pend,i):
        while i<len(inst) and inst[i][0]<=t: pend=tuple(sorted(pend+(inst[i][1],)));i+=1
        if not pend:
            return 0 if i==len(inst) else g(inst[i][0],(),i)
        def arrc(o,p): # waiting cost over next o rounds, arrivals included at their own time
            return len(p)*o+sum(t+o-a for a,_ in inst[i:] if a<=t+o)
        best=10**9
        if i<len(inst): best=arrc(1,pend)+g(t+1,pend,i)
        for S in {(x,) for x in pend}|{(A,x) for x in pend if x[0]==1 and pend.count(A)>=(2 if x==A else 1)}:
            p=list(pend)
            for x in S:p.remove(x)
            o=max(x[1] for x in S);best=min(best,sum(x[1] for x in S)+arrc(o,p)+g(t+o,tuple(p),i))
        return best
    return g(0,(),0)
random.seed(1);mx=0;t0=time.time();c=0
while time.time()-t0<15:
    k=random.randint(1,9);h=random.randint(1,10);ts=random.sample(T4,random.randint(1,4))
    I=[(random.randrange(h),random.choice(ts)) for _ in range(k)];a,o=policy4(I),opt4(I);c+=1
    assert o<=a<=36*o,(I,a,o)
    mx=max(mx,a/o)
print('M=4 policy: instances',c,'max ratio',round(mx,3))
