# interval checks of the numerical constants used in README.md
from mpmath import iv
iv.dps=30; m=iv.mpf; q=m('0.1477'); E=lambda b,p: iv.exp(p*iv.log(m(b)))
def pos(name,x): assert x.a>0,(name,x); print('ok',name,x)
g4=lambda p:E(6,p)+2-2*E(4,p)
pos('p4>1.1477',-g4(m('1.1477'))); pos('p4<1.14773',g4(m('1.14773')))
pos('p4 in [1.1477203,1.1477204]: left',-g4(m('1.1477203'))); pos('right',g4(m('1.1477204')))
pos('2^p+5^(1-p)>3 at 1.14',E(2,m('1.14'))+E(5,1-m('1.14'))-3)
pos("slope of (3/2)^p+2*4^-p-2 at 1 is <0",iv.log(m(4))/2-m('1.5')*iv.log(m('1.5')))
pos("slope of (8/3)^p+8*6^-p-4 at 1 is >0",m(8)/3*iv.log(m(8)/3)-m(4)/3*iv.log(m(6)))
pos("slope of (5/2)^p+2*2^-p+5*10^-p-4 at 1 is >0",m('2.5')*iv.log(m('2.5'))-iv.log(m(2))-iv.log(m(10))/2)
pos('(3/8)^q<8/9',m(8)/9-E(m(3)/8,q)); pos('(2/5)^q<15/16',m(15)/16-E(m(2)/5,q))
t=m('0.001'); R=E((3+6*t+t*t)*t*(2+3*t),q)
pos('family B, t<=0.001: z<4',4*(1-R)-(2+t))
