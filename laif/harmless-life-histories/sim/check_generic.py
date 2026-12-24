"""Rationally independent ages: explicit roots with Re z>0 just outside; uniform mortality of any strength does not help."""
import numpy as np
rng=np.random.default_rng(3)
def det(z,s,g,T,sg,kap=0.):
    # prey 1, predator 2: prey harmed (g[0]) by predators of age sg[0]; predator gains (g[1]) from prey of age sg[1]
    y=[kap/(z+kap)*(1-np.exp(-z*T[j]))/(z*T[j]) if kap else 0 for j in (0,1)]     # y_j = factor * v_j, total abundance, survival 1 up to T_j
    A=np.array([[1+s[0]*(1-y[0])-np.exp(-z*T[0]), g[0]*(np.exp(-z*sg[0])-y[1])],[-g[1]*(np.exp(-z*sg[1])-y[0]),1+s[1]*(1-y[1])-np.exp(-z*T[1])]])
    return A[0,0]*A[1,1]-A[0,1]*A[1,0]
def best(s,g,T,sg,kap=0.,wmax=4000):
    w=np.arange(.05,wmax,.01); ph=np.cos(w*T[0])+np.cos(w*T[1])+np.cos(w*sg[1])-np.cos(w*sg[0])
    out=-9,0
    for w0 in w[np.argsort(-ph)[:300]]:
        z=complex(.02,w0)
        for _ in range(60):
            f=det(z,s,g,T,sg,kap); h=1e-6; st=f/((det(z+h,s,g,T,sg,kap)-det(z-h,s,g,T,sg,kap))/(2*h)); z-=st
            if abs(st)<1e-12: break
        if abs(det(z,s,g,T,sg,kap))<1e-9 and z.real>out[0]: out=z.real,z.imag
    return out
T=(1.,np.sqrt(3)); sg=(np.sqrt(2)/2+.1*np.pi,np.sqrt(5)/2)
for s,ratio in ((.5,.95),(.5,1.05),(.5,1.2),(1.,1.05)):
    r=best((s,s),(ratio*s,ratio*s),T,sg); print("generic ages s",s,"ratio",ratio,"best root",r); assert (r[0]>0)==(ratio>1)
for kap in (1.,10.,100.):
    r=best((0,0),(.1,.1),T,sg,kap); print("only uniform mortality, kappa",kap,"weak interaction .1: root",r); assert r[0]>0
    r=best((.5,.5),(.6,.6),T,sg,kap); print("  cohort limitation .5, interaction .6, kappa",kap,r); assert r[0]>0
