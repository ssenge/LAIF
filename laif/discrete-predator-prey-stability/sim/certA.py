# case th=3/2: N=-W*II >= 0 (Pade bounds for the logarithms)
import sympy as sp, time
from bern import certify
e,u,dl,g,t,s,k=sp.symbols('e u dl g t s k'); R=sp.Rational
def parts(m):
    w=u+e; mu=1-m
    S=mu*3*(1+u)+(1+3*(1+u)*(R(1,2)-R(3,2)*mu))*u+R(9,2)*u**2*(1+u)          # c0 = w u^2 S/(3(1+u))
    b=(e/2-w*mu/2+w*(4-3*mu)*u+R(9,2)*w*u**2)*3*(1+u)+u**2                      # b0 = u b/(3(1+u))
    a=u/2+w*(R(3,4)-R(3,2)*mu)-mu+w*(5-R(3,2)*mu)*u+R(9,2)*w*u**2               # a2 = a + 3e/(2(3w+dl))
    a3=R(1,4)+R(3,2)*w*(1+u)
    return w,S,b,a,a3
def N(m,dl):
    w,S,b,a,a3=parts(m); return w*u**2*S/(3*(1+u))+u*b/(3*(1+u))*dl+(a+3*e/(2*(3*w+dl)))*dl**2+a3*dl**3
if __name__=='__main__':
    OK=[]
    # identity check against the definition of II
    m=sp.symbols('m'); U=u+dl;w=u+e;W=U+e;h=u**2*(3+u)/(6*(1+u));hz=3*dl**2/(2*W*(W+2*w))
    E=u*(1+m*U+U**2)+dl*(m+U+u)
    D=-(W*((1-m)*dl-dl*(U+u)/4-e*hz-u+h)-e*dl+w*(1-R(3,2)*U)*E)
    assert sp.simplify(sp.together(D-N(m,dl)))==0; print('identity ok')
    for m,(lo,hi) in ((1-4*e,(0,R(1,16))),(R(3,4),(R(1,16),R(1,2)))):
        w,S,b,a,a3=parts(m); neg=lambda P:sp.expand(sp.sympify(P).subs(u,-e*t)); bE=(lo,hi); I=(0,1)
        up=(0,R(2,3)); T0=time.time(); c=3*(1+u)
        def go(name,P,vs,box):
            r=certify(sp.expand(P),vs,box); OK.append(r[0]); print(name,(float(lo),float(hi)),r,'%.1fs'%(time.time()-T0),flush=True)
        go('S u>=0',S,[u,e],[up,bE]); go('S u<0',neg(S),[t,e],[I,bE])
        go('b u>=0',b,[u,e],[up,bE]); bn=sp.cancel(neg(b)/e); go('b u<0',bn,[t,e],[I,bE])
        # u>=0, dl>=0
        go('A dl>=0,u>=0',(a+a3*dl)*2*(3*w+dl)+3*e,[u,dl,e],[up,up,bE])
        # dl=-w*s, 0<=s<=1:  N/w * 2(3-s)*c
        Q=2*(3-s)*(u**2*S-u*b*s+c*(a*w*s**2-a3*w**2*s**3))+3*e*c*s**2
        go('dl<0,u>=0,s=uk',sp.cancel(Q.subs(s,u*k)/u**2),[u,k,e],[up,I,bE])
        go('dl<0,u>=0,u=sk',sp.cancel(sp.expand(Q.subs(u,s*k))/s**2),[s,k,e],[I,up,bE])
        # u=-e*t, dl<=0: b0*dl>=0, c0>=0, rest:
        go('dl<0,u<0',sp.cancel(neg(2*(3-s)*(a*w-a3*w**2*s)+3*e)/e),[t,s,e],[I,I,bE])
        # u=-e*t, dl>=0 ; v=1-t
        v=sp.symbols('v'); B=2; cn=neg(c); wn=neg(w); an=neg(a); a3n=neg(a3); Sn=neg(S)
        # (i) dl=e^2*t*g, 0<=g<=B:  N/(e^4 t^2)*2c(3v+e t g)
        P=2*(3*wn+dl)*(wn*e**2*t**2*Sn-e*t*e*bn*dl+cn*(an+a3n*dl)*dl**2)+3*e*cn*dl**2
        P=sp.cancel(sp.expand(P.subs(dl,e**2*t*g))/(e**5*t**2)).subs(t,1-v) if lo==0 else sp.cancel(sp.expand(P.subs(dl,e**2*t*g))/(e**4*t**2)).subs(t,1-v)
        P=sp.expand(P)
        go('dl>0,u<0,(i),g=vk',sp.cancel(sp.expand(P.subs(g,v*k))/v**2),[v,k,e],[I,(0,B),bE])
        go('dl>0,u<0,(i),v=gk',sp.cancel(sp.expand(P.subs(v,g*k))/g**2),[g,k,e],[(0,B),I,bE])
        # (ii) dl=B e^2 t+s, c0>=0 dropped
        P=2*(3*wn+dl)*(cn*(an+a3n*dl)*dl-e**2*t*bn)+3*e*cn*dl
        go('dl>0,u<0,(ii)',P.subs(dl,B*e**2*t+s),[t,s,e],[I,(0,R(7,6)),bE])
    assert len(OK)==22 and all(x is True for x in OK); print('all certified')
