# Section 4: g sources, g targets, m x m phases, h layers, error below 6
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
k=6
for g,m,h,M in((2,2,2,2),(2,2,3,2),(3,2,2,2),(3,2,3,2),(2,3,3,2)):
    Phi=m*m; E={}; lev=0; dem=[]; used=set()
    for i in range(g):
        for sd in 'st':
            n=(2*Phi-1)*k
            for t in range(n): E[(sd,i,t),(sd,i,t+1)]=1
            for r in range(1,Phi+1):
                for a in range(M): E[(sd+'fan',i,a),(sd+'cen',i,r)]=1
    r=0
    for B in range(m):
        b=g+2*g*B
        for rho in range(m):
            r+=1; z=3*h*g*rho; lev+=1
            for i in range(g):
                n=(2*Phi-1)*k
                for sd,pos in(('s',(0,z+h*i)),('t',(h,z+h*b+h*i))):
                    E[(sd+'cen',i,r),(sd,i,(r-1)*k)]=lev
                    E[(sd,i,n-(r-1)*k),('v',)+pos]=lev
            for dl in range(-(g-1),g):
                lev+=1
                for i in range(g):
                    j=i+dl
                    if 0<=j<g:
                        v=b+dl; P=[]
                        for t in range(h):
                            e=(('v',t,z+h*i+t*v),('v',t+1,z+h*i+(t+1)*v))
                            assert e not in used; used.add(e); E[e]=lev; P.append(e)
                        assert P[-1][1]==('v',h,z+h*b+h*j)
                        dem.append((lev,r,i,j,P))
    assert len(dem)==Phi*g*g and len(used)==Phi*g*g*h
    n=(2*Phi-1)*k
    fin=set()
    for lev,r,i,j,P in dem:
        a,d=('sfan',i,0),('tfan',j,0)
        D,C=bfs(adj(E,lev),a)
        assert D[d]==2*(2+(n-2*(r-1)*k)+1)+h and C[d]==1
        base={(a,('scen',i,r)),(d,('tcen',j,r))}
        for e in P:
            x=bfs(adj(E,lev,base|{e}),a)[0].get(d,10**9)-D[d]; assert x>=6; fin.add(x)
    print('beta4 ok g,m,h',g,m,h,'n',len(adj(E,lev)),'demands',len(dem),'errors seen',sorted(fin)[:4])
