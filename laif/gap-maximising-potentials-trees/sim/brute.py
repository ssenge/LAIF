"""Finite differences: random potentials never beat the radial step on the equal 3-star for small M."""
import numpy as np
from gapcheck import g
from unequal import fd
rng=np.random.default_rng(0)
for M in(.5,2.):
    c=round(g(M)[1]*40)/40
    e=fd((1,1,1),lambda j,x:M*(x>c),40);ref=e[1]-e[0];best=0
    for t in range(150):
        V=(rng.random((3,8))>rng.random())*M if t%2 else np.array([[M*(i>=k) for i in range(8)] for k in rng.integers(2,7,3)])
        e=fd((1,1,1),lambda j,x:V[j,min(int(x*8),7)],40);best=max(best,e[1]-e[0])
    print(M,"radial step",ref,"best random",best); assert best<=ref+1e-9
