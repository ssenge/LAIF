"""Builds the network of Theorem 1 as plain threshold layers (L=4) and checks the read-out identity."""
import numpy as np, math
rng=np.random.default_rng(1)
L=4; l=2                                   # mode bits
b=[None,2,2,1]; q=[None,0,2,1]; lam=[None,0,0,0]; n=[0]*4
for j in (3,2,1):
    lam[j]=max([math.ceil(math.log2(n[k])) for k in range(j+1,4)],default=0)
    n[j]=l+3+3*lam[j]+b[j]+q[j]
bits=lambda x,w:np.array([(x>>i)&1 for i in range(w)],int)
def lay(j):                                # index ranges in layer j
    o={};p=0
    for name,w in (('mu',l),('rho',1),('sig',1),('chi',1),('al',lam[j]),('A',lam[j]),('B',lam[j]),('v',b[j]),('o',q[j])):
        o[name]=np.arange(p,p+w);p+=w
    assert p==n[j]; return o
I=[None]+[lay(j) for j in (1,2,3)]
blk=lambda j:'A' if j%2==0 else 'B'        # block that indexes the one-hots of layer j
free=lambda j:list(I[j]['v'])+list(I[j]['o'])
def match(j,name,code):                    # affine form  -(Hamming distance to code)
    w=np.zeros(n[j]);c=0
    for i,bt in zip(I[j][name],code): w[i]+=2*bt-1; c-=bt
    return w,c
def channel(j):
    U=free(j);N=len(U);w=np.zeros(n[j]);w[U]=1;w[I[j]['sig']]=N;w[I[j]['chi']]=2*N
    return w,-(N+1)
def rand_g(m): return rng.integers(-9,10,m).astype(float),float(rng.integers(-20,21))+.5
W=[None]*4;G={}
for j in (1,2):                            # layer j -> j+1
    A=np.zeros((n[j+1],n[j]));c=np.zeros(n[j+1])
    for name in ('mu','al','A','B'):
        for a,s in zip(I[j+1][name],I[j][name]): A[a,s]=1;c[a]=-1
    for name,mode in (('rho',j+1),('sig',j)):
        a=I[j+1][name][0]; A[a],c[a]=match(j,'mu',bits(mode,l))
    a=I[j+1]['chi'][0]; A[a],c[a]=channel(j)
    for ad,u in enumerate(free(j+1)):
        if u in I[j+1]['v']:
            p=np.zeros(n[j]);p[I[j]['v'][list(I[j+1]['v']).index(u)]]=1;pc=-1
        else: p,pc=match(j,blk(j+1),bits(list(I[j+1]['o']).index(u),lam[j]))
        s,sc=match(j,'al',bits(ad,lam[j])); g,gc=rand_g(n[j]); G[j,ad]=(g,gc,p,pc)
        K=abs(g).sum()+abs(gc)+1; M=2*(K*(lam[j]+1)+K)
        A[u]=M*p+K*s+g; c[u]=M*pc+K*sc+gc+M/2; A[u,I[j]['rho'][0]]-=M/2
    W[j]=(A,c)
nout=4;A=np.zeros((nout,n[3]));c=np.zeros(nout);A[0],c[0]=channel(3)
for w in range(1,nout): A[w],c[w]=rand_g(n[3])
W[3]=(A,c)
nz=2*lam[1]+b[1]; Z=((np.arange(2**nz)[:,None]>>np.arange(nz))&1)
tot=0
for t in (1,2,3):
    for ad in range(len(free(t+1)) if t<3 else 1):
        X=np.zeros((len(Z),n[1]));X[:,I[1]['mu']]=bits(t,l);X[:,I[1]['rho']]=t==1
        X[:,I[1]['al']]=bits(ad,lam[1]);X[:,np.r_[I[1]['A'],I[1]['B'],I[1]['v']]]=Z
        S=[None,X]
        for j in (1,2,3): S.append((S[j]@W[j][0].T+W[j][1]>=0).astype(float))
        y=S[t]
        if t<3:
            g,gc,p,pc=G[t,ad];tie=(y@p+pc)==0
            assert tie.any() and (S[4][tie,0]==(y[tie]@g+gc>=0)).all(); tot+=tie.sum()
            assert (S[4][~tie,0]==0).all()
        else: assert (S[4][:,1:]==(y@W[3][0][1:].T+W[3][1][1:]>=0)).all()
        # transported state is the fixed map of the proof
        if t>=2:
            idx=X[:,I[1][blk(2)]]@(2**np.arange(lam[1]))
            assert (S[2][:,I[2]['o']]==(idx[:,None]==np.arange(q[2]))).all() and (S[2][:,I[2]['v']]==X[:,I[1]['v'][:b[2]]]).all()
print("sizes",n[1:],"outputs",nout,"ok, read-outs checked:",tot)
