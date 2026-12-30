# Exact check of the nested block family in R^(k+2); see the section on more coordinates in the README.
# Sequence S_0 = v, B1, w_1, B1, ..., w_K, B1 (level 1 blocks use y_1); S_j = every vector of S_(j-1) followed by a level j+1 block.
# value(S) = smallest integer box T (units 1/q) with a signing keeping every prefix in [-T,T]^dim.
import sys, numpy as np
from fractions import Fraction as F
def build(q,us,g,c,L,K):
    k=len(us); dim=k+2; s=(q-g)//2; assert (q-g)%2==0
    def vec(**kw):
        a=[0]*dim
        for i,x in kw.items(): a[int(i[1:])]=x
        return tuple(a)
    def pair(j,u):  # block of level j (uses coordinate y_j at index j), u in units
        d=[0]*dim; d[0]=q-u; d[j]=-u
        d2=[]
        for x in d:
            assert (x*(q-c))%q==0; d2.append(x*(q-c)//q)
        return [tuple(d),tuple(d2)]*L
    # level-1 sequence
    S=[tuple([s]+[0]*(dim-1))]+pair(1,us[0])
    for kk in range(1,K+1):
        w=[0]*dim; w[0]=q-g; w[dim-1]=(-g if kk%2==1 else g)
        S.append(tuple(w)); S+=pair(1,us[0])
    for j in range(2,k+1):
        B=pair(j,us[j-1]); T=[]
        for x in S: T.append(x); T+=B
        S=T
    assert all(sum(map(abs,x))<=q for x in S)
    return S
def dies(S,q,T,dim):
    n=2*T+1; mult=[n**i for i in range(dim)]
    def enc(P): return P@np.array(mult,dtype=np.int64)
    A=np.zeros((1,dim),dtype=np.int64)  # centered coordinates, origin
    for v in S:
        v=np.array(v,dtype=np.int64)
        B=np.concatenate([A+v,A-v]); B=B[(np.abs(B)<=T).all(axis=1)]
        if len(B)==0: return True
        key=enc(B+T); _,idx=np.unique(key,return_index=True); A=B[idx]
    return False
def Mval(q,us,g,c):
    s=F(q-g,2*q); lam=[F(q-u,u) for u in us]
    return (3*s+sum(l*F(u,q)*(2-F(c,q)) for l,u in zip(lam,us)))/(1+sum(lam))
if __name__=='__main__':
    q,g,c,L,K=map(int,sys.argv[1:6]); us=list(map(int,sys.argv[6:]))
    S=build(q,us,g,c,L,K); dim=len(us)+2
    M=Mval(q,us,g,c); T0=int(M*q) if M*q!=int(M*q) else int(M*q)-1
    print('len',len(S),'M',M,float(M),'T0',T0,flush=True)
    print('box',T0,'dies' if dies(S,q,T0,dim) else 'ALIVE',flush=True)
    print('box',T0+1,'dies' if dies(S,q,T0+1,dim) else 'alive',flush=True)
