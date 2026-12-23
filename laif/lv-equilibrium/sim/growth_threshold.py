# K_+(gamma) and its lower bound K_low(gamma) for gamma > 0, see unbounded-growth-correlated.md; floating point, not interval arithmetic
import numpy as np
q2=np.sqrt(2)
def wedge(A,c,sgn):
    # E[(A z + c e)_-^2 ; sgn*z>0], z,e std normal independent, c>=0 (polar coordinates, exact)
    R=np.hypot(A,c)
    if R==0: return 0.
    d=np.arctan2(c,A)+np.pi        # direction of -(A,c)
    ctr=0. if sgn>0 else np.pi     # half plane centre
    b=abs((d-ctr+np.pi)%(2*np.pi)-np.pi)   # angle between the two half planes' normals
    return R*R/np.pi*((np.pi-b)/2+np.sin(2*b)/4)
def LB(s,a,b):   # inf E p(s z+c e): p>=0, E p z_+=a, |p|<=b, by duality over lambda
    c=np.sqrt(max(0,1-s*s))
    f=lambda l:-l*a-b*np.sqrt(wedge(s+l,c,1)+wedge(s,c,-1))
    lo,hi=-60.,60.
    g=(5**.5-1)/2
    for _ in range(60):
        x=hi-g*(hi-lo); y=lo+g*(hi-lo)
        if f(x)>f(y): hi=y
        else: lo=x
    return f((lo+hi)/2)
if __name__=='__main__':
    rng=np.random.default_rng(0); z,e=rng.normal(size=(2,400000))
    for A,c,sg in ((.3,.5,1),(-1.2,.4,1),(.7,.7,-1)):
        assert abs(wedge(A,c,sg)-(np.minimum(A*z+c*e,0)**2*(sg*z>0)).mean())<.01
    al=np.linspace(.01,np.pi/2,4000)
    print('gamma  sqrt2/(1+gamma)  K_low  K_+')
    for g in (.05,.1,.2,.3,.5,.7,.9,.99):
        KA=q2*np.max(1/(1/np.sin(al)+g*(np.sin(al)-np.cos(al))))
        def feas(K,n):  # largest slack over s of  s/sqrt2-K(1/2+g*L/sqrt2); >=0 means K in F(g) (floating point)
            best=-9
            for s in np.linspace(K/q2,1,n):
                a=s/q2-K/2; b2=1-q2*K*s+K*K/2
                if b2<0 or a>np.sqrt(b2/2)+1e-12: continue
                best=max(best,s/q2-K*(.5+g*max(0,K*s/2+LB(s,a,np.sqrt(b2)))/q2))
            return best>=0
        K=q2-.004                      # scan from sqrt2 down to the first feasible K, then refine
        while not feas(K,300): K-=.004
        lo,hi=K,K+.004
        for _ in range(6):
            m=(lo+hi)/2
            if feas(m,2000): lo=m
            else: hi=m
        print('%.2f  %.4f %.4f %.4f'%(g,q2/(1+g),KA,hi),flush=True)
        assert q2/(1+g)<KA<=hi+1e-3 and hi<q2
