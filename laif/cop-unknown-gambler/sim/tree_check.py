# Exact check of a lower-bound certificate (Lemmas 2 and 3) for the tree: centre, m legs, each leg = path of l vertices whose last vertex carries k leaves.
# certificate: k,l,U, a (sitter weight), times g_i (in units of b=k+l), prices Q_i; everything is read as a decimal and treated as an exact rational.
# All arithmetic with integers, rounded down: the printed value is a rigorous lower bound for liminf v/n.
import json,sys
from fractions import Fraction as Fr
def check(c):
    k,l,U=c['k'],c['l'],c['U']; b=k+l; a=Fr(c['a']); T=[Fr(g)*b for g in c['g']]; Q=[Fr(q) for q in c['Q']]; M=len(T)
    assert 0<=a<=1 and len(Q)==M and T[0]==0 and Q[-1]==0 and all(T[i]<T[i+1] and Q[i]>=Q[i+1]>=0 for i in range(M-1))
    S=10**30; fl=lambda x:(x.numerator*S)//x.denominator
    q=[fl(x) for x in Q]                                       # price per step, rounded down
    r=[Fr(k-1,k)**u for u in range(U+1)]
    drop=lambda s,ds,u: a*ds/Fr(k)+(1-a)*r[u]/k                # F(s,u)-F(s+ds,u+1)
    D=[[[fl(T[i]*drop(0,ds,u)) for i in range(M)] for ds in (0,1)] for u in range(U)]
    F=lambda s,u: a*Fr(k-s,k)+(1-a)*r[u]
    term=lambda s,u:[fl(T[i]*F(s,u)) for i in range(M)]
    end=T[-1]
    leaf={s:term(s,U) for s in range(1,k+1)}; hub=None; out=None   # layer u+1
    for u in range(U-1,-1,-1):
        nl={}; nh={}; no={}
        for s in range(0 if u==0 else 1, min(u,k)+1 if u else 1):
            h=[]
            for i in range(M):
                v=[]
                if s<k: v.append(q[i]+D[u][1][i]+leaf[s+1][i])
                if s>=1: v.append(q[i]+D[u][0][i]+leaf[s][i])
                h.append(min(v))
            o=[0]*M; o[M-1]=fl(end*F(s,u))
            for i in range(M-2,-1,-1): o[i]=min(o[i+1],(1+l)*q[i]+h[i])
            if s>=1:
                nl[s]=[min(q[i]+D[u][0][i]+leaf[s][i], q[i]+h[i], l*q[i]+o[i]) if i<M-1 else fl(end*F(s,u)) for i in range(M)]
            nh[s]=h; no[s]=o
        for s in range(min(u,k)+1,k+1): nl[s]=[10**60]*M        # not reachable: more distinct leaves than leaf steps
        leaf=nl; out=no
    V=out[0][0]; I=sum((T[i+1]-T[i])*(Q[i]+Q[i+1])/2 for i in range(M-1))
    return (Fr(V,S)-I)/b
if __name__=='__main__':
    for f in sys.argv[1:]:
        c=json.load(open(f)); v=check(c); w=(v.numerator*10**6)//v.denominator
        print(f,'k',c['k'],'l',c['l'],'a',c['a'],'certified lower bound >=',w/10**6,' above 3/2:',v>Fr(3,2),flush=True)
