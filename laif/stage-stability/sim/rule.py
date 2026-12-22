"""Rates set by the row sums, as in arXiv:2610.23557: phi = max(0, q - xi_1) + Delta, gam = max(0, q - xi_2) + Delta, xi = row sums of X.
Bulk threshold: self-consistent K_c. Extra rank-one term: outlier condition 1 = h(z), h(z) = E[ d (gam-phi) / (z+kappa) ] / (z+q), xi = s(1,1) + d(1,-1)."""
import numpy as np
GX,GW=np.polynomial.legendre.leggauss(40)
def comp(br):                      # composite Gauss-Legendre rule on the intervals between the sorted break points
    br=np.unique(br); h=np.diff(br)/2; return (br[:-1,None]+h[:,None]*(GX+1)).ravel(),(h[:,None]*GW).ravel()
def parts(K,De,r,c):
    """Quadrature over xi_1 = u and the regression residual, split at the kinks xi_a = q."""
    q=1+c; V=K*K*(2+2*r); C=4*r*K*K; b=C/V; t=np.sqrt(V-C*b); g=np.sqrt(V); T=9
    u,wu=comp(np.r_[np.linspace(-T*g,T*g,13),np.clip([q-.3,q,q+.3],-T*g,T*g)]); wu=wu*np.exp(-u*u/2/V)/np.sqrt(2*np.pi*V)
    X1=[];X2=[];WW=[]
    for ui,wi in zip(u,wu):
        v,wv=comp(np.r_[np.linspace(b*ui-T*t,b*ui+T*t,9),np.clip(q,b*ui-T*t,b*ui+T*t)]); X1.append(np.full(v.size,ui)); X2.append(v); WW.append(wi*wv*np.exp(-(v-b*ui)**2/2/t/t)/np.sqrt(2*np.pi)/t)
    x1,x2,W=map(np.concatenate,(X1,X2,WW)); s=(x1+x2)/2; d=(x1-x2)/2; ph=np.maximum(0,q-x1)+De; ga=np.maximum(0,q-x2)+De
    return W,q,s,d,ph,ga,ph+ga+1-c
def bulk(K,De,r,c):
    W,q,s,d,ph,ga,k=parts(K,De,r,c); m=(W*((ph-ga)/k)**2).sum(); a=(W/k**2).sum()
    T=np.array([[1+3*r,1-r],[1-r,1-r]])@np.array([[1/q**2,m/q**2],[0,a]]); return K*K*max(np.linalg.eigvals(T).real)
def out(K,De,r,c,z=0): W,q,s,d,ph,ga,k=parts(K,De,r,c); return (W*d*(ga-ph)/(k+z)).sum()/(q+z)
def root(f):
    a,b=.3,20.
    if f(b)<1: return np.inf
    for _ in range(18):
        m=(a+b)/2; a,b=(m,b) if f(m)<1 else (a,m)
    return a
if __name__=='__main__':
    print('rho  Delta c | K bulk   K outlier   h(0) at K bulk')
    for c in (1,.3):
        for r in (-.3,-.2,0,.3,.7):
            for De in (.01,.1,.5,1,3):
                kb=root(lambda K:bulk(K,De,r,c)); ko=root(lambda K:out(K,De,r,c)); print('%.1f %5.2f %.1f | %.4f  %.4f   %.3f'%(r,De,c,kb,ko,out(kb,De,r,c) if kb<20 else np.nan))
    W,q,s,d,ph,ga,k=parts(.961,.05,0,1); R=(s+d>q)&(s-d>q); print('Delta .05, rho 0, K .961: species with both row sums above q: fraction %.4f, share of E[1/kappa^2] %.2f'%(W[R].sum(),(W/k**2)[R].sum()/(W/k**2).sum()))
    print('sampled communities, S = 120, rates from the row sums: rightmost real part at 0.85 K_c, 1.2 K_c (means of 6)')
    rng=np.random.default_rng(8); S=120
    for r,De,c in ((0,.5,1),(0,3,1),(.7,.5,1),(-.2,.5,1),(-.3,1,1),(0,.5,.3)):
        kb=root(lambda K:bulk(K,De,r,c)); C=np.linalg.cholesky((1-r)*np.eye(4)+r*np.ones((4,4))); q=1+c; o=[]
        for f in (.85,1.2):
            v=[]
            for _ in range(6):
                X=(rng.normal(size=(S,S,4))@C.T).reshape(S,S,2,2)*f*kb/S**.5; X[np.arange(S),np.arange(S)]=0; xi=X.sum((1,3))
                ph=np.maximum(0,q-xi[:,0])+De; ga=np.maximum(0,q-xi[:,1])+De
                X[np.arange(S),np.arange(S)]=np.stack([np.stack([-1-ph,ph-c],-1),np.stack([ga-c,-1-ga],-1)],1)
                v.append(np.linalg.eigvals(X.transpose(0,2,1,3).reshape(2*S,2*S)).real.max())
            o.append(np.mean(v))
        print('rho %.1f Delta %.2f c %.1f  K_c %.3f | %.3f %.3f'%(r,De,c,kb,*o),flush=True); assert o[0]<0<o[1]
