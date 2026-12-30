"""Unequal stars: candidate maximiser with all d_j equal, first-order test (polygon rule), finite-difference check. Convex class: FD."""
from gapcheck import *
from scipy.sparse import lil_matrix, csc_matrix
from scipy.sparse.linalg import eigsh
def cut_for(mu,a,M):   # cut c in edge of length a with d(step)=mu; d decreases in c
    f=lambda c:dval(step(c,M,a))-mu
    return brentq(f,1e-9,a-1e-9,xtol=1e-12) if f(1e-9)*f(a-1e-9)<0 else None
def prof(c,a,M,lam,N=4000):
    """u with Neumann leaf, u(leaf)=1: integral u^2, u(c), u(hub), u'(hub) outward"""
    b=a-c; k=sqrt(abs(M-lam)); hyp=M>lam
    f=(lambda y:np.cosh(k*y)) if hyp else (lambda y:np.cos(k*y))
    y=np.linspace(0,b,N+1); v=f(y); uc=v[-1]; pc=k*sinh(k*b) if hyp else -k*sin(k*b)
    l=sqrt(lam); z=np.linspace(0,c,N+1); w=uc*np.cos(l*z)+pc/l*np.sin(l*z)
    from scipy.integrate import simpson
    return simpson(v*v,x=y)+simpson(w*w,x=z),uc,w[-1],-(-uc*l*sin(l*c)+pc*cos(l*c))
def multi(A,M):
    lo=max(dval(step(a-1e-9,M,a)) for a in A)+1e-7; hi=min(dval(step(1e-9,M,a)) for a in A)-1e-7
    if lo>=hi: return None
    def gap(mu):
        E=[step(cut_for(mu,a,M),M,a) for a in A]
        return mu-bis(lambda l:(lambda F:None not in F and sum(F)<0)([logder(e,l) for e in E]),0,mu)
    r=minimize_scalar(lambda m:-gap(m),bounds=(lo,hi),method='bounded',options={'xatol':1e-10})
    mu=r.x; C=[cut_for(mu,a,M) for a in A]; l1=mu+r.fun
    P=[prof(c,a,M,l1) for c,a in zip(C,A)]; nn=sum(p[0]/p[2]**2 for p in P)
    R=[];S=[]
    for (c,a,p) in zip(C,A,P):
        q=prof(c,a,M,mu); Rj=(p[1]/p[2])**2/nn/(q[1]**2/q[0]); R.append(Rj); S.append(sqrt(Rj)*abs(q[3])/sqrt(q[0]))
    return -r.fun,mu,C,R,S,2*max(S)<sum(S)
def direct(A,M,tries=4):
    rng=np.random.default_rng(2); b=(0,)
    for _ in range(tries):
        x0=rng.random(len(A))*.4+.3
        G=lambda c:-(lambda s:s[1]-s[0])(star([step(min(max(x,0),a),M,a) for x,a in zip(c,A)]))
        r=minimize(G,x0,method='Nelder-Mead',options={'maxiter':400,'xatol':1e-8,'fatol':1e-11})
        r=minimize(G,r.x,method='Nelder-Mead',options={'maxiter':300,'xatol':1e-8,'fatol':1e-11})
        if -r.fun>b[0]: b=(-r.fun,r.x)
    return b
def fd(A,q,N=200):     # finite volumes, hub cell shared
    n=len(A);D=1+n*N;H=lil_matrix((D,D));w=np.zeros(D);V=np.zeros(D)
    for j,a in enumerate(A):
        h=a/N
        idx=[0]+[1+j*N+i for i in range(N)]
        for i in range(N):
            s,t=idx[i],idx[i+1];H[s,s]+=1/h;H[t,t]+=1/h;H[s,t]-=1/h;H[t,s]-=1/h
            m=h*q(j,(i+.5)*h)/2
            for z in(s,t): w[z]+=h/2;V[z]+=m
    H=H.tocsc();s=1/np.sqrt(w)
    from scipy.sparse import diags
    return np.sort(eigsh(diags(s)@(H+diags(V))@diags(s),k=n+1,sigma=-.5,return_eigenvectors=False))
if __name__=='__main__':
    for A,M in(((1,1.02,1.05),2.),((1,1.03,1.05,1.08),2.),((1,1,1.1),2.),((1,1,1.2),2.),((1,1.1,1.1),2.),((.9,1,1),2.)):
        r=multi(A,M);d=direct(A,M)
        print(A,M,"multiple:",r and (round(r[0],7),"cuts",np.round(r[2],4),"R",np.round(r[3],4),"sumR",round(sum(r[3]),5),"polygon",r[5]),"direct",round(d[0],7),np.round(d[1],4),flush=True)
    A,M=(1,1.02,1.05),2.;r=multi(A,M);print("FD",fd(A,lambda j,x:M*(x>r[2][j])))
    def ok(e,M,two): 
        r=multi((1,1,1+e) if not two else (1,1+e,1+e),M); return r is not None and r[5]
    for M in(.5,2.):
        for two in(0,1): print("M",M,"two long" if two else "one long","multiplicity test holds up to eps ~",bis(lambda e:ok(e,M,two),0,.4,9))
    # convex class, equal 3-star: radial hinge versus hinge rising from one leaf (path-convex)
    for M in(1.,10.,30.,60.,100.,300.):
        def sy(s): e=fd((1,1,1),lambda j,x:M*max(x-s,0)/(1-s),100); return e[1]-e[0]
        def le(s):
            q=lambda j,x:M*max(((1-x) if j==0 else 1+x)-s,0)/(2-s)
            e=fd((1,1,1),q,100);return e[1]-e[0]
        f=lambda h,b:minimize_scalar(lambda s:-h(s),bounds=(0,b),method='bounded',options={'maxiter':14})
        a,b=f(sy,.95),f(le,1.9);print("convex M",M,"radial",round(-a.fun,5),"s",round(a.x,3),"one-leaf",round(-b.fun,5),"s",round(b.x,3),flush=True)
