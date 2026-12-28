/* Interval branch and bound for Lemma 4 of proof.md.  Shows M <= -MARGIN on the whole parameter domain.
   Variables: r,J,th,s2,z,xi (x=z+xi),Y.  mode 0: Y in [1,3], full bound.  mode 1: Y>=3, evaluated at Y=3, no pi term.
   Every interval operation is rounded outward by one ulp or more.   cc -O3 -ffp-contract=off c3_bb.c -o c3_bb -lm ; ./c3_bb 0 ; ./c3_bb 1  */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
#define NV 7
#define MARGIN 1e-6
#define BIG 1e30
typedef struct {double l,h;} I;
static inline double dn(double x){return x-fabs(x)*2.220446049250313e-16-1e-300;}
static inline double up(double x){return x+fabs(x)*2.220446049250313e-16+1e-300;}
static inline double mn(double a,double b){return a<b?a:b;}
static inline double mx(double a,double b){return a>b?a:b;}
static inline I K(double a){I r={a,a};return r;}
static inline I add(I a,I b){I r={dn(a.l+b.l),up(a.h+b.h)};return r;}
static inline I sub(I a,I b){I r={dn(a.l-b.h),up(a.h-b.l)};return r;}
static inline I mul(I a,I b){double p=a.l*b.l,q=a.l*b.h,s=a.h*b.l,t=a.h*b.h;I r={dn(mn(mn(p,q),mn(s,t))),up(mx(mx(p,q),mx(s,t)))};return r;}
static inline I pos(I a){I r={mx(a.l,0),mx(a.h,0)};return r;}          /* used only for quantities known to be >=0, or for max(0,.) */
static inline I cap(I a,double l,double h){I r={mx(a.l,l),mn(a.h,h)};return r;} /* intersection with a proved range */
static inline double divlo(double a,double b){return a<=0?0:(b<=0?BIG:dn(a/b));} /* lower bound of a/b for a>=0, b>0 upper bound */
/* returns upper bound of M, or -BIG if box infeasible */
static int MODE;
static double bound(const I*v){
  I r=v[0],J=v[1],th=v[2],s2=v[3],z=v[4],xi=v[5],Y=v[6],one=K(1);
  I e=mul(r,J), l=pos(sub(one,J)), omr=pos(sub(one,r));
  I omd=mul(J,omr);                       /* 1-d */
  I d=cap(sub(one,omd),0,1);
  I omt=pos(sub(one,th));
  I g=cap(sub(one,mul(omd,omt)),0,1);     /* g=1-(1-d)(1-th) */
  I h=sub(d,mul(mul(omr,th),l)); if(h.h<0) return -BIG; h=cap(h,0,1);
  if(g.h<=0) return -BIG;
  double base=up(0.75-dn(0.25/g.h)); if(base<=-MARGIN) return base;
  I lam=sub(l,s2); if(lam.h<=0) return -BIG; lam=pos(lam);
  I c=sub(sub(z,e),s2); if(c.h<0) return -BIG; c=pos(c);
  I lz=sub(lam,z); if(lz.h<0) return -BIG; lz=pos(lz);
  I x=add(z,xi), oms=sub(one,s2);
  if(sub(sub(oms,e),x).h<0) return -BIG;
  I omx=pos(sub(one,x));                  /* 1-x >= s2+e > 0 */
  /* (b): Phi(x)>=z */
  { double a=-BIG,b=-BIG; if(x.l<=l.h) a=sub(d,mul(h,omx)).h; if(x.h>=l.l) b=mn(d.h,mul(g,x).h);
    if(mx(a,b)<z.l) return -BIG; }
  if(MODE==0){ /* (d): Phi(s2+y)>=s2+e */
    I X=add(s2,mul(Y,e)); double a=-BIG,b=-BIG; if(X.l<=l.h) a=sub(d,mul(h,sub(one,X))).h; if(X.h>=l.l) b=mn(d.h,mul(g,X).h);
    if(mx(a,b)<add(s2,e).l) return -BIG; }
  /* negative terms */
  I w=sub(mul(mul(K(2),g),z),lam); double q=w.l>0?w.l:(w.h<0?-w.h:0); q=dn(q*q);
  double t1=divlo(q,up(4*up(up(g.h*lam.h)*e.h)));
  double t2=divlo(dn(omr.l*th.l),up(4*up(g.h*r.h)));
  I w2=sub(mul(K(2),g),one); double q2=w2.l>0?w2.l:(w2.h<0?-w2.h:0); q2=dn(q2*q2);
  double t3=divlo(dn(s2.l*q2),up(4*up(g.h*e.h)));
  if(q<=0)t1=0; if(t2<0)t2=0; if(q2<=0||s2.l<=0)t3=0;
  double res3=up(up(base-t1)-t2), res=up(res3-t3); if(res<=-MARGIN) return res;
  /* U* */
  double ul=0,uh=0;
  { double hi_s2r = r.l>0?up(s2.h/r.l):(s2.h>0?BIG:0), lo_s2r=divlo(s2.l,r.h);
    I n=mul(Y,sub(l,x)); double a=dn(n.l-hi_s2r), b=up(n.h-lo_s2r);
    if(a>0) ul=mx(ul,dn(a/omx.h)); if(b>0) uh=mx(uh,omx.l>0?up(b/omx.l):BIG);
    double hi_zr = r.l>0?up(z.h/r.l):(z.h>0?BIG:0), lo_zr=divlo(z.l,r.h);
    n=mul(Y,lam); a=dn(n.l-hi_zr); b=up(n.h-lo_zr);
    if(a>0) ul=mx(ul,dn(a/oms.h)); if(b>0) uh=mx(uh,oms.l>0?up(b/oms.l):BIG); }
  /* Umax=min(Y,(lam-z)/e) */
  double ml=mn(Y.l,divlo(lz.l,e.h)), mh=mn(Y.h,e.l>0?up(lz.h/e.l):BIG);
  if(ul>mh) return -BIG;
  if(uh>mh) uh=mh; if(ml<ul) ml=ul;       /* U*<=Umax */
  /* xi/J + r */
  double tj=dn(divlo(xi.l,J.h)+r.l);
  double zl=lam.h>0?dn(z.l/lam.h):0; if(zl<0)zl=0;
  I M2=add(x,e);
  double a2s=divlo(mx(0,sub(mul(M2,lam),mul(z,oms)).l),up(oms.h*e.h));   /* lower bound of (A2*-z)/e = max(0,(M2*lam/(1-s2)-z)/e) */
  I A2s={z.l,mx(z.h,up(mul(M2,lam).h/mx(oms.l,1e-9)))};
  I y=mul(Y,e); int actsure=(MODE==0)&&(y.h<=c.l), actposs=(MODE==0)&&(y.l<=c.h);
  int nanflag=0; double G=BIG,G3=BIG;
  /* second bound: s2-term and U* kept together through q=s2/r (convex piecewise linear in q) */
  double kap=divlo(q2,up(4*up(g.h*J.h))), ql=divlo(s2.l,r.h), qh=r.l>0?up(s2.h/r.l):BIG, AA=mul(Y,sub(l,x)).l;
  for(int k=0;k<2;k++){
    if(k==1&&MODE==1) break;               /* pi=0: only (A1*,A2*) is needed */
    I U; if(k==0){U.l=ul;U.h=mx(uh,ul);} else {U.l=ml;U.h=mx(mh,ml);}
    I T=pos(sub(Y,U)), A1=add(z,mul(U,e)); A1.h=mn(A1.h,lam.h);
    double D=dn(dn(g.l*(lam.h>0?dn(A1.l/lam.h):0))-up(up(h.h*r.h)*T.h)); if(D<0)D=0;
    double aa=dn(g.l*zl), bb=mn(dn(h.l*tj),BIG); if(aa<0)aa=0; if(bb<0)bb=0; double ab=dn(aa-bb); if(aa>=bb&&ab<0)ab=0;
    /* U*aa+(Y-U)*bb with U in [U.l,U.h], U<=Y: affine in U, increasing in Y */
    double u0=aa>=bb?U.l:mn(U.h,Y.l), b0=aa>=bb?dn(dn(u0*ab)+dn(Y.l*bb)):dn(dn(u0*aa)+dn(dn(Y.l-u0)*bb)); if(b0<0)b0=0;
    double s0=dn(aa-bb),b3; if(aa>=bb){ if(s0<0)s0=0; double sl=up(s0/omx.h), qs=(kap>=sl)?ql:mx(ql,mn(AA,qh)), ex=dn(AA-qs); if(ex<0)ex=0;
        b3=dn(dn(dn(Y.l*bb)+dn(kap*qs))+dn(s0*dn(ex/omx.h))); } else b3=dn(b0+dn(kap*ql)); if(b3<0)b3=0;
    /* the bound is affine in U on [ul,Umax]; at the point U=ul it is sharper, provided the A2-coefficient D stays >=0 there */
    double Ds=-1,bs=0,frs=0,neg=-BIG; if(k==0){ I P=K(ul), Tp=sub(Y,P), A1p=add(z,mul(P,e)); if(Tp.l<0)Tp.l=0;
      Ds=dn(dn(g.l*(lam.h>0?dn(A1p.l/lam.h):0))-up(up(h.h*r.h)*Tp.h)); bs=dn(dn(aa*ul)+dn(Tp.l*bb)); frs=lam.l>0?dn(1-up(A1p.h/lam.l)):0; if(frs<0)frs=0;
      if(Ds<0&&r.l>0){ /* D<0 at U=ul: use z<=A2<=M2, i.e. (A2-z)/e <= xi/(J r)+1 */
        double th0=dn(Tp.l*h.l), co=dn(th0+dn(Ds/r.l)); if(co>=0) neg=dn(dn(dn(aa*ul)+dn(mn(divlo(xi.l,J.h),BIG)*co))+dn(dn(th0*r.l)+Ds)); } }
    /* A2=A2* */
    double pi=0; if(actsure){ double nu=dn(lam.l-up(Y.h*A2s.h)); double de=sub(lam,y).h; if(nu>0&&de>0) pi=dn(nu/de); if(pi<0)pi=0; }
    double fr=lam.l>0?dn(1-up(A1.h/lam.l)):0; if(fr<0)fr=0;
    double g1=dn(dn(b0+dn(mn(a2s,BIG)*D))+dn(dn(g.l*fr)*pi)); if(k==0&&Ds>=0) g1=mx(g1,dn(dn(bs+dn(mn(a2s,BIG)*Ds))+dn(dn(g.l*frs)*pi))); if(k==0) g1=mx(g1,neg); if(isnan(g1)||isnan(b3))nanflag=1; if(g1<G)G=g1; double r1=dn(dn(b3+dn(mn(a2s,BIG)*D))+dn(dn(g.l*fr)*pi)); if(r1<G3)G3=r1;
    if(actposs){ /* kink A2=max(A2*,lam/Y), pi=0 there */
      double kk=divlo(mx(0,sub(lam,mul(Y,z)).l),up(Y.h*e.h));
      double g2=dn(b0+dn(mn(mx(a2s,kk),BIG)*D)); if(k==0&&Ds>=0) g2=mx(g2,dn(bs+dn(mn(mx(a2s,kk),BIG)*Ds))); if(k==0) g2=mx(g2,neg); if(isnan(g2))nanflag=1; if(g2<G)G=g2; double r2=dn(b3+dn(mn(mx(a2s,kk),BIG)*D)); if(r2<G3)G3=r2; }
  }
  if(isnan(G)||isnan(G3)||nanflag) return BIG;   /* never decide on a NaN */
  return mn(up(res-G),up(res3-G3));
}
static int contract(I*v){ /* removes only points outside the domain */
  for(int k=0;k<3;k++){ double el=dn(v[0].l*v[1].l); if(el<0)el=0;
    v[3].h=mn(v[3].h,up(v[4].h-el)); v[4].l=mx(v[4].l,dn(v[3].l+el));
    v[4].h=mn(v[4].h,up(up(1-v[1].l)-v[3].l)); v[3].h=mn(v[3].h,up(up(1-v[1].l)-v[4].l));
    v[5].h=mn(v[5].h,up(up(up(1-el)-v[3].l)-v[4].l));
    v[1].h=mn(v[1].h,up(up(1-v[3].l)-v[4].l));
    if(v[0].l>0) v[1].h=mn(v[1].h,up(up(v[4].h-v[3].l)/v[0].l));
    if(v[1].l>0) v[0].h=mn(v[0].h,up(up(v[4].h-v[3].l)/v[1].l));
    for(int i=0;i<NV;i++) if(v[i].l>v[i].h) return 0; }
  return 1; }
static I *st; static long cap_=0,n=0;
static void push(const I*b){ if((n+1)*NV>cap_){cap_=cap_?2*cap_:1<<20;st=realloc(st,cap_*sizeof(I));} memcpy(st+n*NV,b,NV*sizeof(I)); n++; }
#ifndef WGT
#define WGT 1
#define RAT 0.1
#endif
#ifdef LIB
double bound_ext(const double*lo,const double*hi,int mode){MODE=mode; I v[NV]; for(int i=0;i<NV;i++){v[i].l=lo[i];v[i].h=hi[i];} return bound(v);}
int contract_ext(double*lo,double*hi){I v[NV]; for(int i=0;i<NV;i++){v[i].l=lo[i];v[i].h=hi[i];} int r=contract(v); for(int i=0;i<NV;i++){lo[i]=v[i].l;hi[i]=v[i].h;} return r;}
#endif
int main(int c,char**a){
  MODE=atoi(a[1]); double tl=c>2?atof(a[2]):600; clock_t t0=clock(); I b[NV]={{0,1},{0,1},{0,1},{0,.5},{0,1},{0,1},{1,3}}; if(MODE==1) b[6]=K(3);
  push(b); long cnt=0,bad=0; double minw=1; 
  while(n){ I x[NV]; n--; memcpy(x,st+n*NV,sizeof x); cnt++; if(!contract(x)) continue;
    double u=bound(x); if(u<=-MARGIN) continue;
    double best=-1,W=0; int bi=0; for(int i=0;i<NV;i++) W=mx(W,x[i].h-x[i].l);
    for(int i=0;i<NV;i++){ double w=x[i].h-x[i].l; if(w<=0||w<RAT*W) continue; I s=x[i]; double m=.5*(s.l+s.h), z4=m-.25*w, z5=m+.25*w;
      x[i]=K(z4); double p=bound(x); x[i]=K(z5); double q=bound(x); x[i]=s; double U0=mn(u,20); p=p<=-BIG?U0:mx(p,-1); q=q<=-BIG?U0:mx(q,-1);
      double sc=2*U0-mn(p,20)-mn(q,20)+WGT*w; if(sc>best){best=sc;bi=i;} }
    double w=x[bi].h-x[bi].l; if(w<minw)minw=w; if(w<1e-9){bad++; if(bad<5){printf("tiny box ");for(int i=0;i<NV;i++)printf("[%g,%g] ",x[i].l,x[i].h);printf("u=%g\n",u);} continue;}
    I s=x[bi]; double m=.5*(s.l+s.h); x[bi].h=m; push(x); x[bi].h=s.h; x[bi].l=m; push(x);
    if((cnt&0xFFFFF)==0){ double t=(double)(clock()-t0)/CLOCKS_PER_SEC; if(t>tl){ printf("TIME OUT mode %d boxes %ld stack %ld minw %g; current ",MODE,cnt,n,minw); for(int i=0;i<NV;i++)printf("[%g,%g] ",x[i].l,x[i].h); printf("\n"); 
        double vol=0; for(long k=0;k<n;k++){double p=1;for(int i=0;i<NV;i++)if(i<6||MODE==0)p*=st[k*NV+i].h-st[k*NV+i].l;vol+=p;} printf("remaining volume fraction %g\n",vol/(MODE==0?1:.5)); return 1;} }
  }
  printf("mode %d: %s  boxes %ld, undecided %ld, smallest split width %g, %.1f s\n",MODE,bad?"FAILED":"VERIFIED M<=-1e-6",cnt,bad,minw,(double)(clock()-t0)/CLOCKS_PER_SEC);
  return bad!=0;}
