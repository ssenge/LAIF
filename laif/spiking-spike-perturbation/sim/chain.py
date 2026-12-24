"""Lower bound for a chain of L leaky integrate-and-fire neurons with reset-to-mod (threshold 1), exact rational arithmetic.
Neuron k gets w_k * output of neuron k-1 plus a side input: spikes with integer amplitudes, weight DELTA (identical in both runs).
The first neuron also gets the perturbation nu. The script builds the inputs, then runs the network twice from these inputs alone."""
from fractions import Fraction as F
import math
def trunc(x): return math.floor(x) if x>=0 else -math.floor(-x)
def build(w,M,eps,DELTA):
    L=len(w); u=[F(0)]*L; v=[F(0)]*L; D=[F(0)]*L; p1=F(0); events=[]
    def step(beta,ptarget,want):
        """decay by beta, leaky sum of nu becomes ptarget; want[k](c, beta*D) gives the wanted integer jump of D_k"""
        nonlocal p1
        nu=ptarget-beta*p1; p1=ptarget; side=[]; o=o2=0
        for k in range(L):
            p=p1 if k==0 else w[k]*D[k-1]; c=p-beta*D[k]; j=want(k,c,beta*D[k])
            i1,i2=(F(0),nu) if k==0 else (w[k]*o,w[k]*o2)
            fr=c-math.floor(c)
            for x in [n+s*fr/2 for n in range(-3,4) for s in (1,-1)]+[n+s*(1-fr)/2 for n in range(-3,4) for s in (1,-1)]+[n+s*F(1,q) for q in (2,3,16,4096,2**30) for s in(1,-1) for n in range(-3,4)]+[-c/2]:
                a=round((x-beta*u[k]-i1)/DELTA); y=beta*u[k]+i1+a*DELTA; y2=beta*v[k]+i2+a*DELTA
                if trunc(y2)-trunc(y)==j: break
            else: raise Exception(('no choice',k,float(c),j))
            o,o2=trunc(y),trunc(y2); u[k]=y-o; v[k]=y2-o2; D[k]=beta*D[k]+o2-o; side.append(a)
            assert D[k]==p+u[k]-v[k]
        events.append((beta,nu,side))
    def near(goal):            # possible jumps: ceil or floor of c, and one less in size, since trunc is 0 on (-1,1)
        def f(k,c,d):
            hi=math.ceil(abs(c)); lo=max(0,math.floor(abs(c))-1); s=1 if c>=0 else -1
            return s*max(lo,min(hi,s*round(goal(k)-d)))
        return f
    gaps=[eps**(L-j) for j in range(L)]      # waiting time after setting neuron j, smaller for the first neurons
    for j in reversed(range(L)):
        tiny=eps**(2*L+2)
        step(1-tiny,tiny,lambda k,c,d: math.ceil(c))                                   # wave up
        step(1-tiny,-tiny,lambda k,c,d: math.floor(c) if k<j else near(lambda k:1)(k,c,d))      # neurons before j down, j stays near 1
        step(1-gaps[j],-tiny,lambda k,c,d: near(lambda k:0 if k<j else 1)(k,c,d))
    step(1-tiny,F(M),lambda k,c,d: math.ceil(c))
    return events
def run(w,ev,DELTA,with_nu):
    L=len(w); u=[F(0)]*L; outs=[]
    for beta,nu,side in ev:
        o=0; row=[]
        for k in range(L):
            y=beta*u[k]+(w[k]*o if k else (nu if with_nu else 0))+side[k]*DELTA; o=trunc(y); u[k]=y-o; row.append(o)
        outs.append((beta,row))
    return outs
if __name__=='__main__':
    for w,M in (([1],1),([1,1],1),([1]*3,1),([1]*4,1),([1]*5,1),([1,2],1),([1,2,3],1),([1,3,1,2],2),([1,1,1],3)):
        eps=F(1,2000); DELTA=F(1,2**300)
        ev=build(w,M,eps,DELTA); A=run(w,ev,DELTA,False); B=run(w,ev,DELTA,True)
        p=F(0); mp=0
        for b,nu,_ in ev: p=b*p+nu; mp=max(mp,abs(p))
        D=[F(0)]*len(w); mx=[F(0)]*len(w)
        for (b,r),(_,r2) in zip(A,B):
            D=[b*d+y-x for d,x,y in zip(D,r,r2)]; mx=[max(m,abs(d)) for m,d in zip(mx,D)]
        bd=[F(M)+1]; old=[M+2]
        for x in w[1:]: bd.append(x*bd[-1]+1); old.append(x*old[-1]+2)
        assert mp==M and all(m<b for m,b in zip(mx,bd))
        print('weights',w,'|nu| =',M,' reached',['%.4f'%float(m) for m in mx],' bound',[int(b) for b in bd],' bound with 2 thresholds per layer',old)
