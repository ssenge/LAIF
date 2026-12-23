"""Learned linear skip against extra neurons and frozen skips, exact population gradient, 50 starts per cell.
The asserts compare the loss with a Monte Carlo estimate and the gradient with a finite difference."""
import numpy as np,time,json
def rel(W,T):
    """Gradient of the ReLU part and loss 1/2 E(f_W-f_T)^2, batched over starts."""
    rw=np.linalg.norm(W,axis=2)+1e-300; rt=np.linalg.norm(T,axis=2); S=np.concatenate([W,T],1); r=np.concatenate([rw,rt],1); sg=np.concatenate([np.ones(rw.shape),-np.ones(rt.shape)],1)
    c=np.clip(W@S.transpose(0,2,1)/(rw[:,:,None]*r[:,None,:]),-1,1); s=np.sqrt(1-c*c); g=np.pi-np.arccos(c); w=sg*r
    G=((s@w[:,:,None])*W/rw[:,:,None]+(g*sg[:,None,:])@S)/(2*np.pi)
    return G,(rw[:,:,None]*(s+g*c)*w[:,None,:]).sum((1,2))/(2*np.pi)
def self_energy(T):
    r=np.linalg.norm(T,axis=2); c=np.clip(T@T.transpose(0,2,1)/(r[:,:,None]*r[:,None,:]),-1,1)
    return (r[:,:,None]*r[:,None,:]*(np.sqrt(1-c*c)+(np.pi-np.arccos(c))*c)).sum((1,2))/(2*np.pi)
def loss(W,b,T):
    # rel's second value = E f_W^2 - E f_W f_T
    r=np.linalg.norm(W,axis=2)+1e-300; ww=self_energy(W+0); _,a=rel(W,T); tt=self_energy(T)
    return .5*(ww+tt-2*(ww-a))+.5*(b*b).sum(1)+.5*(b*(W.sum(1)-T.sum(1))).sum(1)
def run(T,W,arm,steps=10000):
    n,d=len(T),T.shape[2]; b=np.zeros((n,d)) if arm!='ls' else T.sum(1)/2
    P=[W,b]; M=[0*p for p in P]; V=[0*p for p in P]
    for t in range(1,steps+1):
        G,_=rel(P[0],T); G=G+P[1][:,None,:]/2; g=P[1]+(P[0].sum(1)-T.sum(1))/2
        lr=.01*min(1,2*(1-t/steps)); on=arm=='skip' or (arm=='early' and t<=1000)
        for i,x in ((0,G),(1,g)) if on else ((0,G),):
            M[i]=.9*M[i]+.1*x; V[i]=.999*V[i]+.001*x*x; P[i]=P[i]-lr*(M[i]/(1-.9**t))/(np.sqrt(V[i]/(1-.999**t))+1e-10)
    return loss(P[0],P[1],T)
def wilson(x,n,z=1.96):
    p=x/n; q=1+z*z/n; c=(p+z*z/2/n)/q; h=z*np.sqrt(p*(1-p)/n+z*z/4/n/n)/q; return round(float(c-h),2),round(float(c+h),2)
if __name__=='__main__':
    R=np.random.default_rng(5); W=R.normal(size=(1,3,4)); T=R.normal(size=(1,2,4)); b=R.normal(size=(1,4)); X=R.normal(size=(3000000,4)); f=np.maximum(X@W[0].T,0).sum(1)+X@b[0]-np.maximum(X@T[0].T,0).sum(1)
    assert abs((f*f).mean()/2/loss(W,b,T)[0]-1)<.01
    D=0*W; D[0,1,2]=1e-6; assert abs((loss(W+D,b,T)-loss(W-D,b,T))[0]/2e-6-(rel(W,T)[0]+b[:,None,:]/2)[0,1,2])<1e-6
    t0=time.time(); out=[]; N=50
    for k in (8,16,32):
        for tea in ('orthonormal','random'):
            R=np.random.default_rng(10000+k+(tea=='random')); T=np.repeat(np.eye(k)[None],N,0) if tea=='orthonormal' else R.normal(size=(N,k,k)); T=T/np.linalg.norm(T,axis=2)[:,:,None]
            var=self_energy(T)-(k/np.sqrt(2*np.pi))**2; W0=R.normal(size=(N,k+2,k))/k**.5
            for arm,ms in (('plain',(0,1,2)),('skip',(0,1)),('ls',(0,1)),('early',(0,1))):
                for e in ms:
                    r=run(T,W0[:,:k+e].copy(),arm)/var; x=int((r<1e-6).sum()); out.append(dict(k=k,teacher=tea,arm=arm,width=k+e,solved=x,n=N,ci=wilson(x,N),median=float(np.median(r)),worst=float(r.max()),values=r.tolist()))
                    print(f'k={k} {tea} {arm} width k+{e}: solved {x}/{N} {wilson(x,N)} median {np.median(r):.1e} worst {r.max():.1e} {time.time()-t0:.0f}s',flush=True); json.dump(out,open('skip_experiment.json','w'))
