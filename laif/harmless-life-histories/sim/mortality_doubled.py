# pair: E=pressure of predators; scalar decreasing map f; doubled system nontrivial <=> 2-cycle of f
import numpy as np
rng=np.random.default_rng(2)
def mk(rng,pure=False):
    m=rng.integers(1,4);D=np.sort(rng.exponential(2,m));c=rng.exponential(1,m)*np.exp(rng.uniform(0,3,m)*(D/D.max()))
    if pure:D=D[:1]*0+ rng.uniform(.1,3);c=c[:1]
    De=D.max()*rng.uniform(1,1.5);r1=rng.uniform(.2,6);r2=rng.uniform(-3,3);B=rng.uniform(.1,20)
    return D,c,De,r1,r2,B
def f(E,P):
    D,c,De,r1,r2,B=P
    return max(0,r2+B*max(0,r1-De*E)*np.dot(c,np.exp(-D*E)))     # c2/q2=1, y/q1 in B
def fix(P):
    lo,hi=0,f(0,P)
    for _ in range(80):
        m=(lo+hi)/2;lo,hi=(m,hi) if f(m,P)>m else (lo,m)
    return lo
def run(pure,N):
    bad=[];k=0
    for _ in range(N):
        P=mk(rng,pure);E=fix(P);D,c,De,r1,r2,B=P
        if E<1e-6 or r1-De*E<1e-6: continue
        d=B*(De*np.dot(c,np.exp(-D*E))+(r1-De*E)*np.dot(c*D,np.exp(-D*E)))
        if d>.98: continue
        k+=1;x=0.
        for _ in range(3000):
            y=f(f(x,P),P)
            if abs(y-x)<1e-13:break
            x=y
        if E-x>1e-3*E: bad.append((round(d,3),round(x/E,3),round(f(x,P)/E,3),[np.round(q,3).tolist() for q in P]))
    return k,bad
if __name__=="__main__":
    for pure in (True,False):
        k,bad=run(pure,6000);print("pure" if pure else "mixed",k,"locally harmless;",len(bad),"with alternating solution",sorted(bad,key=lambda t:t[0])[:2])
