# Lemma 6.1 with GENERIC null types over a prime field (no grid of atoms), c = 2 and control c = 3; and the decay of the signal left at mass ~ tau.
import numpy as np, itertools, math
p=2**31-1; rng=np.random.default_rng(11)
inv=lambda a:pow(int(a)%p,p-2,p)
def fr(a,b=1): return a%p*inv(b)%p
def G(x,c,side):
    """one source: dict of exponents of (e1,..,ec) per side, e_j = mark_j - 1, probability of j hits in c draws"""
    o={}; z=(0,)*(2*c); o[z]=1
    for j in range(1,c+1):
        k=list(z); k[side*c+j-1]=1; o[tuple(k)]=math.comb(c,j)*pow(x,j,p)*pow(1-x,c-j,p)%p
    return o
def mul(a,b):
    o={}
    for k,v in a.items():
        for l,w in b.items(): m=tuple(i+j for i,j in zip(k,l)); o[m]=(o.get(m,0)+v*w)%p
    return o
def Phi(t,c):
    q={(0,)*(2*c):1}
    for s in (0,1):
        for x in t[s]: q=mul(q,G(int(x)%p,c,s))
    return q
def lin(a,b,f):
    o=dict(a)
    for k,v in b.items(): o[k]=(o.get(k,0)+f*v)%p
    return o
def null(m,n):
    x=[int(v) for v in rng.integers(1,p,m)]; y=[int(v) for v in rng.integers(1,p,n-1)]; return (x,y+[(sum(x)-sum(y))%p])
def solvable(cols,rhs,extra):
    keys=sorted(set().union(*cols,rhs)); idx={k:i for i,k in enumerate(keys)}
    M=np.zeros((len(keys)+len(extra),len(cols)+1),np.int64)
    for j,c in enumerate(cols+[rhs]):
        for k,v in c.items(): M[idx[k],j]=v
    for i,e in enumerate(extra): M[len(keys)+i,:-1]=e
    r=0
    for j in range(M.shape[1]):
        nz=np.nonzero(M[r:,j])[0]
        if not len(nz): continue
        if j==M.shape[1]-1: return False,r
        i=r+nz[0]; M[[r,i]]=M[[i,r]]; M[r]=M[r]*inv(M[r,j])%p
        f=M[:,j].copy(); f[r]=0; M=(M-(f[:,None]*M[r][None])%p)%p; r+=1
        if r==len(M): break
    return True,r
tests={"(1;1)":([1],[1]),"(1/2;1/2)":([fr(1,2)],[fr(1,2)]),"(2/5;1/5,1/5)":([fr(2,5)],[fr(1,5)]*2),"(1/3,2/3;1)":([fr(1,3),fr(2,3)],[1]),"(3/7;3/7)":([fr(3,7)],[fr(3,7)]),
  "(1/2,1/2;1/3,2/3)":([fr(1,2)]*2,[fr(1,3),fr(2,3)]),"(1,1/4;1/2,3/4)":([1,fr(1,4)],[fr(1,2),fr(3,4)])}
for c in (2,3):
    one={(0,)*(2*c):1}
    two=lin(G(1,c,0),one,-1); twoq=lin(G(1,c,1),one,-1); sg=mul(two,twoq)     # signal: all c draws hit on both sides
    first={}; 
    k=[0]*(2*c); k[0]=1; first[tuple(k)]=c                                   # derivative of g at 0: c (mark_1 - 1), = 2s for c = 2
    for name,b in tests.items():
        if c==3 and name not in ("(1;1)","(1/2;1/2)"): continue
        m=max(len(b[0]),len(b[1]))+2; N=[([],[])]; D={2:{3:260,4:700},3:{3:900}}[c][m]
        for _ in range(D): N.append(null(int(rng.integers(1,m+1)),int(rng.integers(1,m+1))))
        S=[t for t in N if len(t[0])<m and len(t[1])<m][:D//2]
        P=[Phi(t,c) for t in N]; Q=[mul(first,Phi(t,c)) for t in S]
        rhs=mul({k:-v%p for k,v in sg.items()},lin(Phi(b,c),one,-1)); ex=[[1]*len(Q)+[0]*len(P),[0]*len(Q)+[1]*len(P)]
        ok,rk=solvable(Q+P,rhs,ex); nul,rk0=solvable(P,rhs,[[1]*len(P)]); self_,_=solvable(P,Phi(b,c),[])
        print(f"c={c} type {name}: -sig sig'(Phi_b-1) in span of 2s Phi and Phi with both sums 0: {ok} (rank {rk}, columns {len(Q)+len(P)}); null types alone: {nul} (rank {rk0}, columns {len(P)}); Phi_b itself in the pool span: {self_}",flush=True)
# decay of 16 sum (sig sig' Law)^2/Law * tau for Law = Poisson(tau) clusters (1/2;1/2): one unit of signal hidden at mass ~ tau/2 with 1 source per side in total
def marg(j,Nm,cache={}):
    M=np.zeros((Nm,Nm)); M[0,0]=1
    return M
for tau,Nm in ((2,14),(4,18),(8,24),(16,34),(32,50)):
    jm=int(tau+9*math.sqrt(tau)+12); M=np.zeros((Nm,Nm)); M[0,0]=1; L=np.zeros((Nm,)*4)
    for j in range(jm):
        L+=math.exp(-tau+j*math.log(tau)-math.lgamma(j+1))*M[:,:,None,None]*M[None,None]
        N=M/4; N[1:]+=M[:-1]/2; N[:,1:]+=M[:,:-1]/4; M=N
    d=L.copy(); d*=-1; d[:,1:]+=L[:,:-1]; e=-d; e[:,:,:,1:]+=d[:,:,:,:-1]; ok=L>1e-250
    chi=float((e[ok]**2/L[ok]).sum()); print(f"tau {tau}: lost mass {1-L.sum():.1e}, A = 16 tau chi^2 = {16*tau*chi:.3f}, A*tau = {16*tau*tau*chi:.2f}",flush=True)
print("ALL DONE")
