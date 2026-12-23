# x_i' = x_i(1-x_i+K(Gx)_i) for S = 1500, one matrix per case, starts uniform in [0.5,1.5]; adaptive midpoint steps in log x.
# Prints (time, |x|^2/S, root mean square of the time mean of x); a run stops when |x|^2/S exceeds 10^6 or at time 60.
import numpy as np
S=1500
def run(g,K,seed,T=60,cap=1e6):
    r=np.random.default_rng(seed); A=r.normal(size=(S,S)); U=np.triu(A,1); B=np.tril(A,-1)
    c=np.sqrt(1-g*g); G=(U+g*U.T+c*B)/np.sqrt(S); G[np.diag_indices(S)]=r.normal(size=S)*np.sqrt((1+g)/S)
    y=np.log(r.uniform(.5,1.5,S)); t=0; I=np.zeros(S); out=[]; nxt=5
    while t<T:
        x=np.exp(y); f=1-x+K*(G@x); h=min(.05,.1/np.abs(f[x>1e-6]).max())
        x2=np.exp(y+h/2*f); f2=1-x2+K*(G@x2); y=np.maximum(y+h*f2,-600); I+=h*x2; t+=h
        q=(np.exp(2*y)).mean()
        if t>=nxt or q>cap:
            m=I/t; out.append((float(round(t,1)),float('%.3g'%q),float(round(np.sqrt((m**2).mean()),2)))); nxt+=5 if nxt<20 else 20
        if q>cap: break
    return out
for g,Ks in ((0,(1.3,1.414,1.5,1.7)),(.5,(.88,.95,1.05)),(-.5,(2.6,2.85,3.2))):
    for K in Ks: print('g',g,'K',K,'limit %.3f'%(2**.5/(1+g)),run(g,K,1),flush=True)
assert run(0,1.7,1)[-1][1]>9e5 and run(0,1.0,1,T=10)[-1][1]<100
