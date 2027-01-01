# rescaling test s -> loss(s z) on frozen encoders: weight decay, bias, last batch norm, pooled views, step noise
import torch,time
torch.set_num_threads(1); torch.manual_seed(0); t0=time.time()
t=torch.linspace(-5,5,17); g=torch.exp(-t*t/2); w=g*.625; w[0]/=2; w[-1]/=2
def loss(z,lam,pool):                       # z: V,B,d ; code convention (times sample size)
    inv=(z-z.mean(0)).square().mean(); u=torch.randn(z.shape[-1],16); u=u/u.norm(dim=0)
    y=(z.reshape(1,-1,z.shape[-1]) if pool else z)@u; a=y[...,None]*t
    e=((a.cos().mean(1)-g)**2+a.sin().mean(1)**2)@w
    return (1-lam)*inv+lam*y.shape[1]*e.mean()
def views(B): x=torch.randn(1,B,8)*torch.linspace(1.5,.3,8); return x+.5*torch.randn(2,B,8)
def run(name,opt,lr,wd=0,pool=False,bn=False,decay=False,lam=.02,B=32,n=2500):
    net=torch.nn.Sequential(torch.nn.Linear(8,16),torch.nn.Tanh(),torch.nn.Linear(16,4)); b=torch.nn.BatchNorm1d(4,affine=False)
    f=lambda x:(b(net(x.reshape(-1,8))) if bn else net(x.reshape(-1,8))).reshape(2,-1,4)
    o=opt(net.parameters(),lr=lr,weight_decay=wd); sc=torch.optim.lr_scheduler.LambdaLR(o,(lambda i:max(1-i/n,1e-3)) if decay else (lambda i:1.))
    for i in range(n): o.zero_grad(); loss(f(views(B)),lam,pool).backward(); o.step(); sc.step()
    v=[]; iv=[]
    for i in range(1500):
        with torch.no_grad(): z=f(views(B))
        iv.append(2*(1-lam)*(z-z.mean(0)).square().mean()); s=torch.ones((),requires_grad=True); v.append(torch.autograd.grad(loss(s*z,lam,pool),s)[0])
    v=torch.stack(v); L=net[2]
    if opt is torch.optim.AdamW: print('  AdamW, expected value %.4f'%-sum((wd*P.detach()**2*((o.state[P]['exp_avg_sq']/(1-.999**n)).sqrt()+1e-8)).sum() for P in (L.weight,L.bias)))
    print('%-46s mean %+.4f  s.e. %.4f   2*(wd/2)*|A,b|^2 = %.4f'%(name,v.mean(),v.std()/1500**.5,wd*(L.weight.square().sum()+L.bias.square().sum())),'2(1-lam)inv %.3f'%torch.stack(iv).mean(),'%.0fs'%(time.time()-t0),flush=True)
S,A=torch.optim.SGD,torch.optim.AdamW
run('SGD lr .1 decayed',S,.1,decay=True)
run('SGD lr .1 decayed, all views in one test',S,.1,decay=True,pool=True)
run('SGD lr .1 decayed, coupled decay .02',S,.1,wd=.02,decay=True)
run('SGD lr .1 decayed, last batch norm (no affine)',S,.1,decay=True,bn=True)
run('SGD lr .3 constant',S,.3)
run('AdamW lr 3e-3 decayed, decay .05',A,3e-3,wd=.05,decay=True)
run('AdamW lr 3e-3 decayed, decay 0',A,3e-3,decay=True)
