# Small-step limit at a=b*de (th=1): third-order averaged drift M3 on Lotka-Volterra cycles. de=e*D, b=e*B.
import sympy as sp, numpy as np
from scipy.integrate import solve_ivp
p,q,e,D,B=sp.symbols('p q e D B',real=True)
x,y=sp.exp(p),sp.exp(q); u=D*(x-1); w=B*(y-1)
H=D*(x-1-p)+B*(y-1-q)
G=u*w/2-B**2*(y**2/2-2*y+q)/2+D**2*(x**2/2-2*x+p)/2-B*B*(y-q)
z=(e*w+e**2*B*u); c=e*B+e**2*B*D
zs=sp.series(z/(1+c),e,0,4).removeO()
dp=sp.expand(-(zs-zs**2/2+zs**3/3)); dq=e*u-e**2*u**2/2+e**3*u**3/3
def inc(f,n):
    r=0
    for i in range(n+1):
        for j in range(n+1-i):
            if i+j: r+=sp.diff(f,p,i,q,j)*dp**i*dq**j/sp.factorial(i)/sp.factorial(j)
    r=sp.expand(r); return [sp.expand(r.coeff(e,k)) for k in range(n+1)]
iH=inc(H,3); iG=inc(G,2)
print('order1',sp.simplify(iH[1]),' order2',sp.simplify(iH[2]+iG[1]))
T=sp.expand(iH[3]+iG[2])
U,V=sp.symbols('u w')
print('T3 =',sp.factor(sp.expand(sp.expand(T.subs(sp.exp(p),(U+D)/D).subs(sp.exp(q),(V+B)/B)).subs({sp.exp(2*p):((U+D)/D)**2,sp.exp(2*q):((V+B)/B)**2,sp.exp(3*p):((U+D)/D)**3,sp.exp(3*q):((V+B)/B)**3}))))
O2=iH[2]; Gp=-p*(y-1)-q*(x-1-p)-D/B*(x*p-x-p**2/2)-B/D*(y*q-y-q**2/2); X=lambda F:-w*sp.diff(F,p)+u*sp.diff(F,q)
c=sp.symbols('c'); pt=[{p:.3,q:.4,D:1.3,B:.7},{p:-.5,q:.2,D:1.3,B:.7},{p:.6,q:-.7,D:1.3,B:.7}]
print('ratio -[dH]_2/(v1.grad G_old) at 3 points (constant would confirm the earlier corrector):',[sp.N((-O2/X(Gp)).subs(P)) for P in pt])
f=sp.lambdify((p,q,D,B),T,'numpy')
for r in (.01,.1,.3,1,3,10,100):
    D0,B0=1/np.sqrt(r),np.sqrt(r)   # B/D=r
    out=[]
    for p0 in (.1,.5,1,1.5,2,2.5):
        g=lambda t,s:[-B0*np.expm1(s[1]),D0*np.expm1(s[0]),f(s[0],s[1],D0,B0),(D0*np.expm1(s[0])*B0*np.expm1(s[1]))**2]
        ev=lambda t,s:s[1]; ev.direction=1; ev.terminal=False
        s=solve_ivp(g,(0,400),[p0,0,0,0],events=ev,rtol=1e-10,atol=1e-12)
        k=[i for i,tt in enumerate(s.t_events[0]) if tt>1e-3][0]
        S=s.y_events[0][k]; out.append(S[2]/S[3])
    print('B/D',r,'<T3>/<u^2w^2> at p0=.1...2.5:',np.array(out).round(5))
