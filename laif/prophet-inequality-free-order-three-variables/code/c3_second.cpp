// Second interval program for Lemma 4 of proof.md, written separately from c3_bb.c.  Outward rounding (FE_UPWARD) with intervals stored as (-lo,hi).
// Charts: A: s2=r*q, q in [0,3].  B: s2>=3r, middle branch of u* inactive.   Y in [1,3] (full) and Y=3,pi=0 (tail).
// Branching: test all halvings, keep the variable with smallest sum of clipped child bounds.
// Arguments: chart (0 = A, 1 = B), tail (0 = full, 1 = Y=3 with pi=0), time limit in seconds.
#include <cfenv>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <ctime>
#pragma STDC FENV_ACCESS ON
static const double INF=INFINITY, MARGIN=1e-6;
struct I{double n,h; double lo()const{return -n;}};
static I mk(double l,double h){return {-l,h};}
static I operator+(I a,I b){return {a.n+b.n,a.h+b.h};}
static I operator-(I a,I b){return {a.n+b.h,a.h+b.n};}
static double M(double a,double b){return a>b?a:b;}
static double m(double a,double b){return a<b?a:b;}
// product of nonnegative intervals: lo = -((-a.lo)*b.lo) rounded up
static I P(I a,I b){double al=M(-a.n,0),bl=M(-b.n,0);return {(-al)*bl,a.h*b.h};}
static I nn(I a){return {m(a.n,0),M(a.h,0)};}
static I cl(I a,double l,double h){return {m(a.n,-l),m(a.h,h)};}
// scalar lower-bound helpers (round down through negation)
static double aL(double a,double b){return -((-a)-b);}
static double sL(double a,double b){return -(b-a);}
static double mL(double a,double b){return (a==0||b==0)?0:-((-a)*b);}
static double dL(double a,double b){return a==0?0:(b==0?INF:(std::isinf(b)?0:-((-a)/b)));} // a>=0,b>=0
static double mU(double a,double b){return (a==0||b==0)?0:a*b;}
static double dU(double a,double b){return a==0?0:(b==0?INF:a/b);}
static bool CH_B,TAIL;
static const double INFEAS=-1e30;
// v: r,J,th,q|s2,z,xi,Y
static double bound(const I*v){
  I one=mk(1,1),r=v[0],J=v[1],th=v[2],z=v[4],xi=v[5],Y=v[6],s2,q;
  if(CH_B){s2=v[3]; q=mk(M(3,dL(s2.lo(),r.h)),dU(s2.h,r.lo())); if(q.lo()>q.h)return INFEAS;}
  else {q=v[3]; s2=P(r,q);}
  I e=P(r,J),l=nn(one-J),omd=P(J,nn(one-r)),d=cl(one-omd,0,1),g=cl(one-P(omd,nn(one-th)),0,1);
  I h=d-P(P(nn(one-r),th),l); if(h.h<0)return INFEAS; h=cl(h,0,1);
  if(g.h<=0)return INFEAS;
  double base=0.75-dL(0.25,g.h);
  I lam=l-s2; if(lam.h<=0)return INFEAS; lam=nn(lam);
  I c=z-e-s2; if(c.h<0)return INFEAS;
  I lz=lam-z; if(lz.h<0)return INFEAS; lz=nn(lz);
  I x=z+xi,oms=nn(one-s2),omx=one-x; { I k=omx-s2-e; if(k.h<0)return INFEAS; } omx=nn(omx);
  { double a=-INF; if(x.lo()<=l.h)a=(d-P(h,omx)).h; if(x.h>=l.lo())a=M(a,m(d.h,g.h*x.h)); if(a<z.lo())return INFEAS; }
  I y=P(Y,e);
  if(!TAIL){ I X=s2+y; if(X.lo()>1)return INFEAS; double a=-INF; if(X.lo()<=l.h)a=(d-P(h,nn(one-X))).h; if(X.h>=l.lo())a=M(a,m(d.h,g.h*X.h)); if(a<(s2+e).lo())return INFEAS; }
  // subtracted square terms
  I gz=P(g,z),w=gz+gz-lam; double wa=w.lo()>0?w.lo():(w.h<0?-w.h:0);
  double t1=dL(mL(wa,wa),4*((g.h*lam.h)*e.h));
  double t2=dL(mL(M(nn(one-r).lo(),0),M(th.lo(),0)),4*(g.h*r.h));
  I w2=g+g-one; double wb=w2.lo()>0?w2.lo():(w2.h<0?-w2.h:0);
  double kap=dL(mL(wb,wb),4*(g.h*J.h));
  double res=(base-t1)-t2;
  // G
  double ql=q.lo(),qh=q.h;
  double gl=g.lo(),hl=h.lo(),rl=r.lo(),zl=z.lo(),xl=xi.lo();
  if(gl<0)gl=0; if(hl<0)hl=0;
  double aa=mL(gl,dL(zl,lam.h));
  double tj=aL(dL(xl,J.h),rl), bb=mL(hl,m(tj,1e300));
  // u* branches
  double third=0; { double t=sL(mL(Y.lo(),lam.lo()),dU(z.h,rl)); if(t>0)third=dL(t,oms.h);} // [(z+y)lam/oms - z]/e = (Y lam - z J/e)/oms = (Y lam - z/r)/oms
  double AA=0; { double t=sL(l.lo(),x.h); if(t>0)AA=mL(Y.lo(),t); }
  double ubar_h=m(Y.h,dU(lz.h,e.lo())), ubar_l=m(Y.lo(),dL(lz.lo(),e.h));
  double mid_l=0; {double t=sL(AA,qh); if(t>0)mid_l=dL(t,omx.h);}
  double ulo=M(third,mid_l); if(ulo>ubar_h)return INFEAS; if(ubar_l<ulo)ubar_l=ulo;
  // a* = max(0,(xi*lam/e + lam - z/r)/oms)
  double aSl=0; {double t=sL(aL(m(dL(mL(xl,lam.lo()),e.h),1e300),lam.lo()),dU(z.h,rl)); if(t>0)aSl=dL(t,oms.h);}
  {double t=sL(aL(mL(xl,lam.lo()),mL(M(0,e.lo()),lam.lo())),mU(z.h,J.h)); if(t>0)aSl=M(aSl,m(dL(dL(t,oms.h),e.h),1e300));}
  double aMl=aL(m(dL(xl,e.h),1e300),1), aMh=dU(xi.h,e.lo())+1;       // (x+e-z)/e
  double aSh; {double t=(dU(mU(xi.h,lam.h),e.lo())+lam.h)-dL(zl,r.h); aSh=t>0?dU(t,oms.lo()):0; aSh=m(aSh,aMh);}
  double aKl=0; {double t=sL(dL(lam.lo(),Y.h),z.h); if(t>0)aKl=m(dL(t,e.h),1e300);}
  double cKl=m(M(aSl,aKl),aMl);
  bool sure=!TAIL&&y.h<=c.lo(), poss=!TAIL&&y.lo()<=c.h;
  double worst=INF;                                                // lower bound for t3+G
  for(int end=0;end<(TAIL?1:2);end++){
    double Ul=end?ubar_l:ulo, Uh=end?M(ubar_h,ubar_l):ulo;
    // f(u) = lower bound of u*aa+(Y-u)*bb;  E = bound at the point u=ulo (or over the range of ubar);
    // Ej = bound of kap*q+f(u(q)) at the end point u(q)=max(third,(AA-q)/omx.h)<=u*(q), minimized over q in the box (aa>=bb only).
    auto f=[&](double u){double t=sL(Y.lo(),u); return aL(mL(u,aa),t>0?mL(t,bb):0);};
    double E,Ej=-INF,uj=0;
    if(end==0){ E=aL(mL(kap,ql),f(ulo));
      if(aa>=bb){ auto uq=[&](double qq){double t=sL(AA,qq);double k=t>0?dL(t,omx.h):0;return M(third,k);};
        auto uqU=[&](double qq){double t=AA-qq;double k=t>0?dU(t,omx.h):0;return M(third,k);};
        double qk=sL(AA,mU(third,omx.h)), q1=M(ql,qk);        // q1 <= true kink (or ql)
        Ej=aL(mL(kap,ql),f(uq(ql))); uj=uqU(ql);
        if(q1<=qh)Ej=m(Ej,aL(mL(kap,q1),f(third))); else Ej=m(Ej,aL(mL(kap,qh),f(uq(qh)))); }
    } else { E=m(f(Ul),f(Uh)); if(Ul<Y.lo()&&Y.lo()<Uh)E=m(E,f(Y.lo())); E=aL(mL(kap,ql),E); }
    I U=mk(Ul,Uh),A1=z+P(U,e); if(end)A1.h=m(A1.h,lam.h);
    I T=nn(Y-U);
    double Al=mL(gl,dL(M(A1.lo(),0),lam.h)), D=sL(Al,mU(mU(h.h,r.h),T.h));
    double base2=mL(kap,ql);
    double fr=lam.lo()>0?M(0,sL(1,A1.h/lam.lo())):0;
    double frj=0; if(end==0&&Ej>-INF&&lam.lo()>0) frj=M(0,sL(1,(z.h+uj*e.h)/lam.lo()));
    double pi=0; if(sure){double As=M(z.h,mU((x+e).h,m(1,dU(lam.h,oms.lo())))); double nu=sL(lam.lo(),mU(Y.h,As)),de=(lam-y).h; if(nu>0&&de>0)pi=dL(nu,de);}
    double p0=mL(mL(gl,fr),pi),pj=mL(mL(gl,frj),pi);
    auto val=[&](double al,double ah,double p0,double pj){ // a=(A2-z)/e in [al,ah], a<=(x+e-z)/e
      al=m(al,1e300);
      double aD=D>=0?mL(al,D):(std::isinf(ah)?-INF:-(ah*(-D)));
      double Tl=M(0,sL(Y.lo(),Uh)),tau=M(0,sL(tj,std::isinf(ah)?INF:mU(r.h,ah)));
      double F2=aL(aL(base2,mL(Ul,aa)),aL(mL(al,Al),mL(mL(hl,Tl),m(tau,1e300))));
      return M(aL(M(aL(E,aD),F2),p0),Ej>-INF?aL(aL(Ej,aD),pj):-INF); };
    double V=val(aSl,aSh,p0,pj); worst=m(worst,V);
    if(poss) worst=m(worst,val(cKl,aMh,0,0));
    if(std::isnan(V)||std::isnan(E)||std::isnan(Ej)||std::isnan(D))return INF;
  }
  double out=res-worst; if(std::isnan(out))return INF; return out;
}
static bool contract(I*v){
  for(int k=0;k<2;k++){
    double rl=v[0].lo(),Jl=v[1].lo(),el=mL(rl,Jl),sl=CH_B?v[3].lo():mL(rl,v[3].lo()),zl=v[4].lo();
    v[4].n=m(v[4].n,-aL(sl,el));                       // z>=s2+e
    v[4].h=m(v[4].h,(1-Jl)-sl);                         // z<=1-J-s2
    zl=v[4].lo();
    v[1].h=m(v[1].h,(1-sl)-zl);
    v[5].h=m(v[5].h,((1-el)-sl)-zl);
    if(CH_B){ v[3].h=m(v[3].h,m(v[4].h-el,(1-Jl)-zl)); v[0].h=m(v[0].h,v[3].h/3); }
    else { double qj=aL(v[3].lo(),Jl); if(qj>0)v[0].h=m(v[0].h,v[4].h/qj); if(rl>0)v[3].h=m(v[3].h,v[4].h/rl-Jl); }
    for(int i=0;i<7;i++)if(v[i].lo()>v[i].h)return false;
  } return true; }
struct B{I v[7];};
extern "C" double bnd(const double*lo,const double*hi,int b,int t){fesetround(FE_UPWARD);CH_B=b;TAIL=t;I v[7];for(int i=0;i<7;i++)v[i]=mk(lo[i],hi[i]);double o=bound(v);fesetround(FE_TONEAREST);return o;}
extern "C" int ctr(double*lo,double*hi,int b){fesetround(FE_UPWARD);CH_B=b;I v[7];for(int i=0;i<7;i++)v[i]=mk(lo[i],hi[i]);int o=contract(v);for(int i=0;i<7;i++){lo[i]=v[i].lo();hi[i]=v[i].h;}fesetround(FE_TONEAREST);return o;}
int main(int ac,char**av){
  CH_B=atoi(av[1]);TAIL=atoi(av[2]);double tl=atof(av[3]);int part=ac>4?atoi(av[4]):0,parts=ac>5?atoi(av[5]):1;
  fesetround(FE_UPWARD); { volatile double a=1,b=3; I t=mk(1,1); double lo=dL(a,b),hi=dU(a,b); if(!(lo<hi)||aL(0.1,b)>=0.1+b||mL(.1,b)>=.1*b){puts("rounding self test failed");return 2;} (void)t; }
  B b0; double H[7]={1,1,1,CH_B?.5:3.,1,1,3}; for(int i=0;i<7;i++)b0.v[i]=mk(0,H[i]); b0.v[6]=mk(TAIL?3:1,3);
  if(parts>1&&!TAIL)b0.v[6]=mk(1+2.0*part/parts,1+2.0*(part+1)/parts);  // part/parts with parts a power of 2: exact
  std::vector<B> st{b0}; long cnt=0,bad=0; double minw=9; clock_t t0=clock();
  while(!st.empty()){ B b=st.back(); st.pop_back(); cnt++;
    if(!contract(b.v))continue; double u=bound(b.v); if(u<=-MARGIN)continue;
    double best=INF; int bi=-1; double cl0=m(u,8); (void)cl0; bool done0=false,done1=false;
    for(int i=0;i<7;i++){ I s=b.v[i]; double wd=s.h-s.lo(); if(wd<=1e-7)continue; double mid=.5*(s.lo()+s.h);
      b.v[i]=mk(s.lo(),mid);double p=bound(b.v); b.v[i]=mk(mid,s.h);double q=bound(b.v); b.v[i]=s;
      bool d0=p<=-MARGIN,d1=q<=-MARGIN; double sc=(d0?0:.02+m(p+MARGIN,8))+(d1?0:.02+m(q+MARGIN,8))-0.02*wd/H[i]-(wd/H[i]>.2?.3*wd/H[i]:0);
      if(sc<best){best=sc;bi=i;done0=d0;done1=d1;} }
    if(bi<0){bad++; if(bad<4){printf("stuck u=%g ",u);for(int i=0;i<7;i++)printf("[%g,%g]",b.v[i].lo(),b.v[i].h);puts("");} if(bad>1000)break; continue;}
    I s=b.v[bi]; double mid=.5*(s.lo()+s.h); minw=m(minw,s.h-mid);
    if(!done0){b.v[bi]=mk(s.lo(),mid);st.push_back(b);} if(!done1){b.v[bi]=mk(mid,s.h);st.push_back(b);}
    if((cnt&0xFFFFF)==0){double t=double(clock()-t0)/CLOCKS_PER_SEC; if(t>tl){double vol=0;for(auto&k:st){double p=1;for(int i=0;i<7;i++)if(i<6||!TAIL)p*=(k.v[i].h-k.v[i].lo())/(b0.v[i].h-b0.v[i].lo());vol+=p;}
      printf("TIMEOUT boxes %ld stack %zu remaining vol %g; current u=%g ",cnt,st.size(),vol,u);for(int i=0;i<7;i++)printf("[%g,%g]",b.v[i].lo(),b.v[i].h);puts("");return 1;}}
  }
  printf("chart %c tail %d part %d/%d: %s boxes %ld undecided %ld minwidth %g time %.1f\n",CH_B?'B':'A',(int)TAIL,part,parts,bad?"FAILED":"VERIFIED M<=-1e-6",cnt,bad,minw,double(clock()-t0)/CLOCKS_PER_SEC); return bad!=0; }
