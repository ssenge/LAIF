# Excursion-level model with the true parameters of G (time unit dLn; visits to h = time/n; body always covered;
# loss = expected fraction while many vertices are left, binomial when < 1e6). Not a direct simulation.
import numpy as np
rg=np.random.default_rng(5)
for lg in (16,24,32,64,128,256,512):
    m=lg//2;i=np.arange(1,m+1);L=4*lg**2;rate=L/(2*np.ceil(L/np.log2(i+1)-1e-9))  # leg entries per unit dLn
    w=np.minimum(2.0**(-i-2.0),1);stat=(rg.exponential(1,(4000,m))/rate).max(1).mean();out=[]
    for tau in (3/16,.75,1.5,3):  # 3/16 = T of the proof (b=3n/4)
        ph=[]
        for _ in range(200):
            left=float(lg);cnt=None;k=0
            while cnt!=0:
                k+=1;f=(w*(rg.random(m)<np.exp(-rate*tau))).sum()
                if cnt is None:
                    if f>0:left+=np.log2(f)
                    if f==0:cnt=0
                    elif left<20:cnt=rg.poisson(2**left)
                else:cnt=rg.binomial(cnt,f)
            ph.append(k)
        out.append("%.2f"%(np.mean(ph)*tau/stat))
    print("lg n=%d static/(dLn)=%.2f  dynamic/static for T=3/16,.75,1.5,3 dLn:"%(lg,stat),*out)
