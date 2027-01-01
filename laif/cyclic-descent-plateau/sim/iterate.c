// Exact cyclic descent on the function of Theorem 2. cc -O2 iterate.c -lm -o iterate; ./iterate p K eta y0 q lam exact
// Table of the README: ./iterate 600 131072 1 6 4.9 1 0 and ./iterate 800 262144 1 6 5.66 1 0
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static double eta,q,lam,T,lr=0; static double Ga,Gy,Val,Pz;
// grad of envelope = projection of eta*v on the curve (-m,1)/W ; solved in l=log(1+r)
static double F(double l,double a,double y){double r=expm1(l),m=1-l/q,W=1+r-l,za=a+m/W/eta,zy=y-1/W/eta;return za/q-r*(zy-m*za)/W;}
static void grad(double a,double y){
  double lo=0,hi=q,l;
  if(F(0,a,y)<=0)l=0; else if(F(q,a,y)>=0)l=q; else{
    double w=1e-4; double c=lr; // bracket around the warm start
    while(1){double x=c-w; if(x<=0)break; if(F(x,a,y)>0){lo=x;break;} hi=x; w*=8;}
    w=1e-4; while(1){double x=c+w; if(x>=hi)break; if(F(x,a,y)<=0){hi=x;break;} lo=x>lo?x:lo; w*=8;}
    double fl=F(lo,a,y),fh=F(hi,a,y); l=.5*(lo+hi); int side=0;
    for(int i=0;i<80&&hi-lo>1e-14*(1+hi);i++){ l=(fl*hi-fh*lo)/(fl-fh); double f=F(l,a,y); if(fabs(f)<1e-14*(1+a/q))break;
      if(f>0){lo=l;fl=f;if(side==1)fh/=2;side=1;}else{hi=l;fh=f;if(side==-1)fl/=2;side=-1;} } }
  lr=l; double r=expm1(l),m=1-l/q,W=1+r-l,za=a+m/W/eta,zy=y-1/W/eta; Pz=(zy-m*za)/W;
  if(Pz<=0){printf("prox value <=0 : stop\n");exit(0);}
  Ga=-lam*m/W;Gy=lam/W;Val=lam*(Pz+(m*m+1)/W/W/2/eta);}
int main(int c,char**v){
  if(c==2){ // gradient table for the independent projection test
    eta=.005;q=5;lam=1;T=expm1(q);double a,y;while(scanf("%lf %lf",&a,&y)==2){lr=q/2;grad(a,y);printf("%.12g %.12g %.12g\n",Ga,Gy,Val);}return 0;}
  int p=atoi(v[1]);long K=atol(v[2]);eta=atof(v[3]);double y0=atof(v[4]);q=atof(v[5]);lam=atof(v[6]);int ex=atoi(v[7]);T=expm1(q);
  double*x=malloc(8*p),*bx=malloc(8*p),*by=malloc(8*p),s=sqrt(.5),eps=sqrt(2)*sin(M_PI/p);
  for(int j=0;j<p;j++){double t=2*M_PI*(j+1)/p;bx[j]=s*cos(t);by[j]=-s*sin(t);}
  double a=0,y=y0;grad(a,y);int b=ex?p-1:0;double u=-(bx[b]*Ga+by[b]*Gy)/s,R2=0;
  for(int j=0;j<p;j++){x[j]=2*u/p*s+4*y0/p*by[j];R2+=x[j]*x[j];}
  double E0=u*u/2+Val,E=E0,m1=0,mi=0,ml=0,dmin=1e9,dmax=0,mP=0,mu=0,mF=0;long half=0;double D=sqrt(R2),pot0=log(E0)+log(D)/(2*p),pm=-1e9;
  for(long k=1;k<=K;k++){double a0=a,g0=hypot(Ga,Gy),ga0=Ga,gy0=Gy,Es=E,dd=0;
    mu=fmax(mu,fabs(u)/g0); double DD=E0/lam; mP=fmax(mP,Gy/lam*(1+a/(q*DD)-log1p(a/(q*DD))));
    double gg=0; for(int j=0;j<p;j++){double h=s*u+bx[j]*Ga+by[j]*Gy;gg+=h*h;}
    for(int j=0;j<p;j++){double gn=hypot(Ga,Gy),t;
      if(!ex)t=s*u+bx[j]*Ga+by[j]*Gy; else{t=0;for(int i=0;i<60;i++){grad(a-bx[j]*t,y-by[j]*t);double r=s*(u-s*t)+bx[j]*Ga+by[j]*Gy;t+=r/(.5+eta*lam/2);if(fabs(r)<1e-15)break;}}
      m1=fmax(m1,fabs(t)/(eps*gn)); x[j]-=t;dd+=t*t;u-=s*t;a-=bx[j]*t;y-=by[j]*t;grad(a,y);mi=fmax(mi,hypot(Ga-ga0,Gy-gy0)/g0);}
    if(k%64==0){u=a=y=0;for(int j=0;j<p;j++){u+=s*x[j];a+=bx[j]*x[j];y+=by[j]*x[j];}grad(a,y);} // resync from x
    E=u*u/2+Val;ml=fmax(ml,(Es-E)*p/g0/g0);double d=(a-a0)/g0;dmin=fmin(dmin,d);dmax=fmax(dmax,d);
    mF=fmax(mF,sqrt(gg/dd)/p);D+=sqrt(dd);pm=fmax(pm,log(E)+log(D)/(2*p)-pot0);
    if(E<E0/2){half=k;break;}
    if((k&(k-1))==0&&k>=K/8)printf("   K=%ld E/E0=%.4f E/(pR2)=%.3e K*E/(p^2R2)=%.3g a=%.4g\n",k,E/E0,E/p/R2,k*E/p/p/R2,a);}
  printf("p=%d q=%.3g eta=%g y0=%g lam=%g ex=%d | t/(eps g)<=%.3f dg/g<=%.4f loss*p/g2<=%.2f da/g in[%.3f,%.3f] gy*W<=%.4f u/g<=%.3f F4:%.3f pot:%.1e E/E0=%.5f E/(pR2)=%.3e half=%ld\n",p,q,eta,y0,lam,ex,m1,mi,ml,dmin,dmax,mP,mu,mF,pm,E/E0,E/p/R2,half);}
