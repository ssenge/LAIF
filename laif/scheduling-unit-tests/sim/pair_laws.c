// Order-by-key policy for two independent jobs with known (or slightly wrong) laws: E d by event simulation of every pair of outcomes,
// against E min(m_i,m_j). Hill climbing on random discrete laws. mode 0: exact laws. mode 1: keys from perturbed laws, cap M.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
#define K 6
static unsigned long long sd; static double rnd(){sd^=sd<<13;sd^=sd>>7;sd^=sd<<17;return (sd>>11)*(1.0/9007199254740992.0);}
typedef struct{int k,inf;double u,p[K],q[K],qh[K];}Law; // inf: no limit used (1+p is the offline time)
static double R;
static double h(const Law*L,const double*q,double z){double s=0;for(int a=0;a<L->k;a++)if(L->p[a]<z)s+=q[a]*(z-L->p[a]);return s;}
static int key(const Law*L,const double*q,double cap,double*al){ // returns 1 if tested
  double top=L->inf?cap:L->u; if(h(L,q,top)<=1+1e-13){*al=top;return L->inf;}
  double lo=0,hi=top; for(int i=0;i<60;i++){double m=(lo+hi)/2; if(h(L,q,m)>=1)hi=m;else lo=m;} 
  // snap to the exact root of the linear piece
  double Q=0,Pq=0; for(int a=0;a<L->k;a++)if(L->p[a]<lo-1e-9){Q+=q[a];Pq+=q[a]*L->p[a];} double r=Q>0?(1+Pq)/Q:hi; *al=fabs(r-hi)<1e-6?r:hi; return 1;}
static double first(int ti,double ai,double ui,double pi,int tj,double aj,double uj,double pj,int ifirst){
  double t=0; double ki=ti?ai:ui,kj=tj?aj:uj; int di=0,dj=0; // di: already tested and waiting
  for(int s=0;s<6;s++){ int I= fabs(ki-kj)<1e-11? ifirst : ki<kj;
    if(I){ if(!ti)return t+ui; if(di)return t+pi; t+=1; if(pi<=ai+1e-11)return t+pi; di=1;ki=pi; }
    else { if(!tj)return t+uj; if(dj)return t+pj; t+=1; if(pj<=aj+1e-11)return t+pj; dj=1;kj=pj; } }
  return 1e9;}
static double off(const Law*L,double p){return L->inf?1+p:fmin(1+p,L->u);}
static void eval(const Law*A,const Law*B,double cap,double*Ed,double*Em,double*oA,double*mA){
  double a,b; int ta=key(A,A->qh,cap,&a),tb=key(B,B->qh,cap,&b); double e0=0,e1=0,m=0; *oA=*mA=0;
  for(int i=0;i<A->k;i++){ *oA+=A->q[i]*(ta?1+A->p[i]:A->u); *mA+=A->q[i]*off(A,A->p[i]);
   for(int j=0;j<B->k;j++){ double w=A->q[i]*B->q[j]; if(w==0)continue; m+=w*fmin(off(A,A->p[i]),off(B,B->p[j]));
    e0+=w*first(ta,a,A->u,A->p[i],tb,b,B->u,B->p[j],0); e1+=w*first(ta,a,A->u,A->p[i],tb,b,B->u,B->p[j],1);} }
  *Ed=fmax(e0,e1);*Em=m;}
static void norm(Law*L){double s=0;for(int a=0;a<L->k;a++){if(L->q[a]<0)L->q[a]=0;s+=L->q[a];} if(s<=0){L->q[0]=1;s=1;} for(int a=0;a<L->k;a++)L->q[a]/=s;
  for(int a=0;a<L->k;a++){if(L->p[a]<0)L->p[a]=0;if(!L->inf&&L->p[a]>L->u)L->p[a]=L->u;}}
static void pert(Law*L,double d){ memcpy(L->qh,L->q,sizeof L->q); if(d<=0)return; // cumulative change at most d in sup norm, sorted by p
  for(int a=0;a<L->k;a++)for(int b=a+1;b<L->k;b++)if(L->p[b]<L->p[a]){double t=L->p[a];L->p[a]=L->p[b];L->p[b]=t;t=L->q[a];L->q[a]=L->q[b];L->q[b]=t;}
  double c=0,prev=0; for(int a=0;a<L->k;a++){c+=L->q[a]; double r=rnd(),ch=c+(a==L->k-1?0:(r<.4?d:r<.8?-d:(2*rnd()-1)*d)); if(ch<prev)ch=prev; if(ch>1)ch=1; if(a==L->k-1)ch=1; L->qh[a]=ch-prev;prev=ch;} }
static void rl(Law*L,double cap,int mode){ L->k=1+(int)(rnd()*K); L->inf=mode&&rnd()<.3; double r=rnd(); L->u= r<.05?rnd(): r<.5?1+rnd()*4: r<.7?2.3660254: r<.95?1+rnd()*(cap-1): 1+rnd()*.2; if(!L->inf&&mode&&L->u<1)L->u=1;
  for(int a=0;a<L->k;a++){r=rnd(); L->p[a]= r<.3?0: r<.6&&!L->inf?L->u: L->inf?rnd()*2*cap: rnd()*L->u; L->q[a]=rnd();} norm(L);}
static void mut(Law*L,double st){ int a=(int)(rnd()*L->k); double r=rnd(); if(r<.35)L->q[a]+=(rnd()-.5)*st; else if(r<.6)L->p[a]+=(rnd()-.5)*st*4; else if(r<.7)L->p[a]=0; else if(r<.8&&!L->inf)L->p[a]=L->u; else if(!L->inf){double o=L->u;L->u+=(rnd()-.5)*st*4; if(L->u<.05)L->u=.05; for(int b=0;b<L->k;b++)if(L->p[b]==o)L->p[b]=L->u;} else L->p[a]*=.5+rnd(); norm(L);}
int main(int c,char**v){ int mode=atoi(v[1]); double cap=atof(v[2]),del=atof(v[3]),secs=atof(v[4]); sd=0x9E3779B97F4A7C15ULL^(atoll(v[5])*1099511628211ULL);
  R=(27+6*sqrt(3))/23; double gb=0,go=0,worst=-1e9; Law A,B,X,Y,GA,GB; long long ev=0,viol=0,tick=0; clock_t t0=clock(); double Ed,Em,o,m;
  double bound0=(1+2/cap)*(R+5*del*cap);
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){ rl(&A,cap,mode);rl(&B,cap,mode); if(rnd()<.3)B=A; pert(&A,mode?del/cap:0);pert(&B,mode?del/cap:0);
    eval(&A,&B,cap,&Ed,&Em,&o,&m); double cur=Ed/Em,st=1; for(int f=0;f<400;){ if((++tick&255)==0&&(double)(clock()-t0)/CLOCKS_PER_SEC>secs)break; X=A;Y=B; if(rnd()<.6)mut(&X,st); if(rnd()<.6)mut(&Y,st); if(mode&&((!X.inf&&X.u<1)||(!Y.inf&&Y.u<1)))continue; pert(&X,mode?del/cap:0);pert(&Y,mode?del/cap:0);
      eval(&X,&Y,cap,&Ed,&Em,&o,&m); ev++; double r=Ed/Em; if(o/m>go)go=o/m; double sl= mode? Ed-(bound0*Em+2*del) : Ed-R*Em; if(sl>worst)worst=sl; if(sl>1e-7)viol++;
      if(r>cur+1e-12){cur=r;A=X;B=Y;f=0;}else{f++; if(f%80==0)st*=.4;} }
    if(cur>gb){gb=cur;GA=A;GB=B;} }
  printf("mode=%d cap=%g delta=%g evals=%lld max E d/E min=%.8f (R=%.8f) max own ratio=%.6f max(lhs-rhs)=%.3e violations=%lld\n",mode,cap,del,ev,gb,R,go,worst,viol);
  Law*Z[2]={&GA,&GB}; for(int q=0;q<2;q++){printf("  %s u=%.4f:",Z[q]->inf?"inf":"lim",Z[q]->u);for(int a=0;a<Z[q]->k;a++)printf(" %.4f@%.4f",Z[q]->q[a],Z[q]->p[a]);puts("");} return viol!=0;}
