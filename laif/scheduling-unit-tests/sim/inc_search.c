// 4th argument: only limits >= rho.
// Local search for bad instances of INC, n up to 200, mixed limits (also u < rho), written from the algorithm statement.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
#define N 256
static int hi; static double phi,rho,w; static unsigned long long sd;
static double rnd(){sd^=sd<<13;sd^=sd>>7;sd^=sd<<17;return (sd>>11)*(1.0/9007199254740992.0);}
typedef struct{double u,p,tie;}J;
static int cj(const void*a,const void*b){const J*x=a,*y=b; if(x->u!=y->u)return x->u<y->u?-1:1; return (x->tie>y->tie)-(x->tie<y->tie);}
static int cd(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return (x>y)-(x<y);}
static double ratio(const J*a,int n,double*slack){
  J s[N]; memcpy(s,a,n*sizeof(J)); qsort(s,n,sizeof(J),cj);
  double t=0,A=0,m[N],D[N]; int i=0,nd=0,L=0,j=0;
  while(j<n&&s[j].u<rho){t+=s[j].u;A+=t;j++;}
  int nn=n-j; for(;j<n;j++){t+=1; if(s[j].p<=w){t+=s[j].p;A+=t;continue;} i=++L;
    if(i<=(1-s[j].u/(phi*phi))*nn+0.5){t+=s[j].p;A+=t;} else D[nd++]=s[j].p;}
  qsort(D,nd,8,cd); for(int k=0;k<nd;k++){t+=D[k];A+=t;}
  for(int k=0;k<n;k++)m[k]=fmin(1+s[k].p,s[k].u); qsort(m,n,8,cd);
  double c=0,O=0; for(int k=0;k<n;k++){c+=m[k];O+=c;}
  *slack=rho*O-A; return O>0?A/O:0;}
static void rj(J*x,int n){ double r=rnd(),u; int i=1+(int)(rnd()*(0.3*n+1)); double T=phi*phi*(1-(i-0.5)/n);
  if(r<.3)u=rho; else if(r<.55)u=T; else if(r<.65)u=T+1e-10; else if(r<.75)u=phi*phi; else if(r<.85)u=rho+rnd()*1.2; else if(r<.9)u=rnd()*rho; else if(r<.95)u=1+rnd()*10; else u=rho+rnd()*.1;
  if(u<0||(hi&&u<rho))u=rho; r=rnd(); double p= r<.35?0: r<.65?u: r<.75?w: r<.83?w+1e-10: r<.9?u-1: rnd()*u; if(p<0)p=0; if(p>u)p=u; x->u=u;x->p=p;x->tie=rnd();}
int main(int c,char**v){ int n=atoi(v[1]); double secs=atof(v[2]); hi=c>4; sd=88172645463325252ULL^(atoll(v[3])*2654435761ULL);
  phi=(1+sqrt(5))/2;rho=(1+sqrt(3+2*sqrt(5)))/2;w=rho-1; J a[N],b[N],g[N]; double gb=0,gs=1e300,sl; long long ev=0; clock_t t0=clock();
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){
    if(rnd()<.4){ double s0=1/(phi*phi),b0=1-rho*s0; int x=(int)(b0*n+.5),s=(int)(s0*n+rnd()*2); // near the claimed tight point
      for(int j=0;j<n;j++){a[j].u=rho;a[j].tie=j<x?0+rnd()*.1:rnd()+.2;a[j].p=(j<n-s)?rho:0; if(a[j].p==0)a[j].tie=2;}}
    else { J ty[4]; int k=1+(int)(rnd()*4); for(int q=0;q<k;q++)rj(ty+q,n); for(int j=0;j<n;j++){a[j]=ty[(int)(rnd()*k)];a[j].tie=rnd();}}
    double cur=ratio(a,n,&sl); int fail=0;
    while(fail<60*n){ memcpy(b,a,sizeof a); int q=1+(int)(rnd()*3); J nw; rj(&nw,n); double r=rnd();
      for(int z=0;z<q;z++){int j=(int)(rnd()*n); if(r<.35)b[j]=nw; else if(r<.5)b[j]=a[(int)(rnd()*n)]; else if(r<.65)b[j].tie=rnd(); else if(r<.8){b[j].p=nw.p<b[j].u?nw.p:b[j].u;} else {double o=b[j].u; int e=b[j].p==o; b[j].u=nw.u; if(e||b[j].p>nw.u)b[j].p=nw.u;}}
      double x=ratio(b,n,&sl); ev++; if(sl<gs)gs=sl; if(x>cur+1e-13){cur=x;memcpy(a,b,sizeof a);fail=0;} else {if(x>=cur-1e-15)memcpy(a,b,sizeof a); fail++;}
      if((ev&1023)==0&&(double)(clock()-t0)/CLOCKS_PER_SEC>secs)break; }
    if(cur>gb){gb=cur;memcpy(g,a,sizeof a);} }
  qsort(g,n,sizeof(J),cj); printf("n=%d evals=%lld max ratio=%.9f (rho=%.9f) min slack=%.6f %s\n",n,ev,gb,rho,gs,gs<-1e-7?"VIOLATION":"ok");
  int run=1; for(int j=1;j<=n;j++){ if(j<n&&fabs(g[j].u-g[j-1].u)<1e-6&&fabs(g[j].p-g[j-1].p)<1e-6){run++;continue;} printf(" %dx(u=%.4f,p=%.4f)",run,g[j-1].u,g[j-1].p);run=1;} puts(""); return 0;}
