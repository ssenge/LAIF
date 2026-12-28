"""Floating-point check of the changed inequalities in PROOF5.md, Section A.7 (recall factor gamma = 1-e): the three integrands of Lemma A1 and Lemma A3."""
import numpy as np
rng=np.random.default_rng(5)
def run(e,eta,M=400000):
    c=2+e-2*eta+2*np.sqrt(e*(1-eta));U1=int(np.ceil(20/eta))
    assert (c-1+eta)**2<=4*e*c,(e,eta)
    U=U1+1+(rng.exponential(1,M)*U1).astype(int);a=rng.uniform(1+e/2-eta/4,1+c/2+eta/U1,M);a1=a-eta/U        # a = a_U, a1 = a_{U-1}
    a1=np.maximum(a1,1+e/2-eta/4);a=a1+eta/U
    g=lambda a:(2*a-2+2*eta)/e
    th=lambda a:c*(1-1/g(a));p=1/g(a);assert p.max()<1 and p.min()>0
    phi=lambda N,F,V,a:a*N*N-N*V+5*N-th(a)*(V-N)*F
    N=np.where(rng.random(M)<.2,U,(rng.random(M)**rng.choice([.2,1,5],M)*U).astype(int)+1).clip(1,U);F=(rng.exponential(1,M)*rng.choice([0,1,100,1e5],M)).astype(int)
    h1=e*U+p*(phi(N-1,F+1,U-1,a1)-phi(N,F,U,a))                               # u < y
    N=N-1;E1=U-c*(N+F+1)+phi(N+1,F,U,a)-phi(N,F,U,a);E2=phi(N,F,U-1,a1)-phi(N,F,U,a)
    h2=(1-p)*E1+p*E2                                                           # y <= u < z
    n=np.arange(U1+1);l3=(1+e/2-eta/4)*n*n-n*U1+5*n-e*n*(n+1)/2                # Lemma A3 (F = 0 is the worst case)
    scale=1e-9*(U+F)*U
    assert (h1>=-scale).all() and (h2>=-scale).all() and (E2>=-scale).all() and l3.max()<=1e-6,(h1.min(),h2.min(),E2.min(),l3.max())
    print(f"gamma={1-e:.2f} eta={eta} c={c:.4f} (limit {2+e+2*np.sqrt(e):.4f}) ok; smallest {h1.min():.3g} {h2.min():.3g} {E2.min():.3g}")
for e in (1,.9,.8,.7,.65,.6):
    for eta in (.002,.0005): run(e,eta)
