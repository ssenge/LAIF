# exact (rational) certificates for the examples of Theorem 5 in PROOF.md (Theorem 4 in README.md); c12 tests the conditions (0.4)
from fractions import Fraction as F
def tri_below(Pi,Q,s,sign,first):
    """True iff every eigenvalue of the level matrix on levels first..n is < s.
    sign=+1: eigenvalues of P (first=1: root killed); sign=-1: of -P after the sign change (first=0)."""
    n=len(Q);loop=[Pi[k]-(Q[k-1] if k else 0)-(Q[k] if k<n else 0) for k in range(n+1)]
    assert min(loop)>=0 and min(Q)>=0
    x=None
    for k in range(n,first-1,-1):
        x=s-sign*F(loop[k],1)/Pi[k]-(F(Q[k]**2)/(Pi[k]*Pi[k+1])/x if k<n else 0)
        if x<=0: return False
    return True
def c12(P): return P[1]>2*P[0] and all(2*P[i-1]*P[i+1]>P[i]**2 for i in range(1,len(P)-1))
def flows(P):
    Q=[F(P[0])]
    for k in range(1,len(P)-1): Q.append(P[k]-Q[-1])
    return Q
if __name__=="__main__":
    # n=3: -lambda_N(P*) > s > mu(P')
    P=(2,5,7,5);assert c12(P);Q=flows(P);s=F(37,40);Q2=[q*F(997,1000) for q in Q]
    assert tri_below(P,Q,s,1,1) and not tri_below(P,Q,s,-1,0)
    assert tri_below(P,Q2,s,1,1) and tri_below(P,Q2,s,-1,0);print("n=3",Q,"ok, s =",s)
    # n=4: lambda_2(P*) > s > mu(P'), and mu(P*)=lambda_2(P*)
    for P,Q2,s in [((1,3,5,5,9),[F(1),F(2),F(299,100),F(201,100)],F(97239137,10**8)),((2,5,7,5,2),[F(2),F(3),F(19,5),F(6,5)],F(9307,10000))]:
        assert c12(P);Q=flows(P)
        assert not tri_below(P,Q,s,1,1) and tri_below(P,Q2,s,1,1) and tri_below(P,Q,s,-1,0)==tri_below(P,Q2,s,-1,0)==(P[0]==1)
        print("n=4",P,[str(q) for q in Q],"lam*>s:",not tri_below(P,Q,s,1,1),"lam2(P')<s:",tri_below(P,Q2,s,1,1),"nu(P*)<s:",tri_below(P,Q,s,-1,0),"nu(P')<s:",tri_below(P,Q2,s,-1,0))
    P=(2,5,7,5,3,1);assert c12(P);print("n=5",[str(q) for q in flows(P)],"leaf total",P[-1]);assert flows(P)[-1]>P[-1]
