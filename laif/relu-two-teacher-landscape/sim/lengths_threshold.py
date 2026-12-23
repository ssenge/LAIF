"""Width 2: largest length ratio rho at which the spurious local minimum of Theorem F still has a positive definite Hessian (40 digits, numerical)."""
import mpmath as mp
mp.mp.dps=40
def K(a,b):
    d=a[0]*b[0]+a[1]*b[1]; c=abs(a[0]*b[1]-a[1]*b[0]); return (c+(mp.pi-mp.atan2(c,d))*d)/(2*mp.pi)
def G(a,b):
    d=a[0]*b[0]+a[1]*b[1]; c=abs(a[0]*b[1]-a[1]*b[0]); n=a[0]**2+a[1]**2; t=mp.pi-mp.atan2(c,d)
    return [(c/n*a[i]+t*b[i])/(2*mp.pi) for i in (0,1)]
def grad(x,T):
    W=[x[i:i+2] for i in range(0,len(x),2)]; o=[]
    for a in W:
        g=[mp.mpf(0)]*2
        for s,S in ((1,W),(-1,T)):
            for b in S:
                h=G(a,b); g=[g[i]+s*h[i] for i in (0,1)]
        o+=g
    return o
def loss(x,T):
    W=[x[i:i+2] for i in range(0,len(x),2)]; s=lambda A,B:sum(K(a,b) for a in A for b in B)
    return (s(W,W)-2*s(W,T)+s(T,T))/2
def H(x,T,h=mp.mpf(10)**-13):
    n=len(x);M=mp.matrix(n)
    for i in range(n):
        p=list(x);q=list(x);p[i]+=h;q[i]-=h
        a,b=grad(p,T),grad(q,T)
        for j in range(n): M[i,j]=(a[j]-b[j])/(2*h)
    return (M+M.T)/2
def newton(x,T):
    for _ in range(60):
        g=grad(x,T); 
        try: d=mp.lu_solve(H(x,T),mp.matrix([-v for v in g]))
        except Exception: return None
        k=min(mp.mpf(1),mp.mpf('.02')/max(abs(v) for v in d)) if max(abs(v) for v in d)>0 else 1
        x=[x[i]+k*d[i] for i in range(len(x))]
        if max(abs(v) for v in grad(x,T))<mp.mpf(10)**-28: return x
    return None
def teach(deg,r): a=mp.radians(deg); return [[mp.mpf(1),mp.mpf(0)],[r*mp.cos(a),r*mp.sin(a)]]

START = {30: (1.008629, .004469604, -5.180066e-6, -.0005717947), 60: (1.005277, .006882689, .0003728753, -.001895335),
         90: (1.001271, .007036154, .001441148, -.00311989), 120: (.9978056, .005395771, .003014266, -.003394012),
         150: (.9956176, .00278096, .00447588, -.002283089), 170: (.994992, .0009036425, .005011066, -.0008520781)}
WANT = {30: .1164, 60: .1107, 90: .1135, 120: .1256, 150: .1498, 170: .1755}
for deg, x in START.items():
    x = [mp.mpf(v) for v in x]; r = dr = mp.mpf('.01'); last = None
    while dr > mp.mpf('2e-5'):
        T = teach(deg, r); y = newton(x, T)
        ok = y is not None and abs(y[2]-x[2])+abs(y[3]-x[3]) < .05 and loss(y, T) > 1e-20 \
            and min(mp.eigsy(H(y, T), eigvals_only=True)) > 0
        if ok: x = y; last = r; r += dr
        else: dr /= 2; r = last + dr
    print(deg, mp.nstr(last, 6), [mp.nstr(v, 6) for v in x], flush=True)
    assert abs(last-WANT[deg]) < 2e-4
