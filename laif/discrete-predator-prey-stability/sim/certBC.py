# cases th=1/U (u<U, U>0) and th=1/u (U<u, u>0): -II >= 0 with rational bounds for the logarithms
import sympy as sp, time
from bern import certify
e,u,U,t,k,j=sp.symbols('e u U t k j'); R=sp.Rational; T0=time.time(); OK=[]
def lnm(x): return -x+x**2*(3+x)/(6*(1+x))            # >= -ln(1+x), x>-1
def B(m,u,U):   # times U*(W^2+4Ww+w^2)*6*(1+u) > 0; ln y >= 3(y^2-1)/(y^2+4y+1), y=W/w>=1
    dl=U-u;W=U+e;w=u+e;Ww=W**2+4*W*w+w**2
    II=(1-m)*dl-(R(1,4)+R(3,4)*e)*(U**2-u**2)+e*dl*(U+u)/(2*U)-3*e*(W**2-w**2)/Ww+lnm(u)
    return sp.cancel(sp.together(-II*U*Ww*6*(1+u)))
def C(m,u,U):   # times u*W*(6W+4D)*6*(1+u) > 0
    D=u-U;W=U+e;w=u+e;E=u*(1+m*U+U**2)-D*(m+U+u)
    II=-(1-m)*D+(R(1,4)+R(3,4)*e)*D*(U+u)-e*D*(U+u)/(2*u)+e*D*(6*W+D)/(W*(6*W+4*D))+lnm(u)+(w/W)*(D/u)*E
    return sp.cancel(sp.together(-II*u*W*(6*W+4*D)*6*(1+u)))
def go(name,P,vs,box):
    P=sp.Poly(sp.expand(P),*vs); mn=[min(q[i] for q in P.monoms()) for i in range(len(vs))]
    P=sum(c*sp.prod([v**(a-b) for v,a,b in zip(vs,q,mn)]) for q,c in P.terms())     # positive monomial factor removed
    r=certify(P,vs,box); OK.append(r[0]); print(name,mn,r,'%.1fs'%(time.time()-T0),flush=True)
I=(0,1);up=(0,R(2,3))
for m,bE in ((1-4*e,(0,R(1,16))),(R(3,4),(R(1,16),R(1,2)))):
    small=bE[0]==0; print('e in',bE)
    P=B(m,k*U,U); go('B u>=0,u=kU',P,[U,k,e],[up,I,bE])
    P=sp.expand(B(m,-e*t,U))
    go('B u<0,t=Uk',P.subs(t,U*k),[U,k,e],[up,(0,R(3,2)),bE])
    P1=P.subs(U,t*k)
    if small:
        go('B u<0,U=tek',sp.expand(P1).subs(k,e*k),[t,k,e],[I,I,bE]); go('B u<0,U=tk,e=kj',sp.expand(P1).subs(e,k*j),[t,k,j],[I,bE,I]); go('B u<0,U=tk,k>=1/16',P1,[t,k,e],[I,(R(1,16),R(2,3)),bE])
    else: go('B u<0,U=tk',P1,[t,k,e],[I,up,bE])
    P=C(m,u,k*u); go('C U>=0',P,[u,k,e],[up,I,bE])
    P=sp.expand(C(m,u,-e*t))
    if small:
        Q=sp.expand(P.subs(u,e*k)); K=4
        go('C U<0,u=ek,t=kj',Q.subs(t,k*j),[k,j,e],[(0,K),I,bE]); go('C U<0,u=ek,k=tj',Q.subs(k,t*j),[t,j,e],[I,(0,K),bE])
        go('C U<0,e=uk',P.subs(e,u*k),[u,k,t],[up,(0,R(1,K)),I])
    else:
        go('C U<0,t=uj',P.subs(t,u*j),[u,j,e],[up,(0,R(3,2)),bE]); go('C U<0,u=tj',P.subs(u,t*j),[t,j,e],[I,up,bE])
assert len(OK)==15 and all(x is True for x in OK); print('all certified:',all(x is True for x in OK),len(OK))
