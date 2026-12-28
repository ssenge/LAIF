// Full simulation of the randomised algorithm for unknown laws (classes, sample, empirical keys) on fixed instances; ALG averaged over its random order.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static unsigned long long sd; static double rnd(){sd^=sd<<13;sd^=sd>>7;sd^=sd<<17;return (sd>>11)*(1.0/9007199254740992.0);}
static int cd(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return (x>y)-(x<y);}
typedef struct{double k;int o,j,run;}Ev; static int ce(const void*a,const void*b){const Ev*x=a,*y=b; if(x->k!=y->k)return x->k<y->k?-1:1; return x->o-y->o;}
static double *U,*P; static int n;
static void inst(int f){ // fixed instance number f (oblivious adversary)
  double z0=(3+sqrt(3))/2; for(int j=0;j<n;j++){ double r=(j+.5)/n,g=fmod(j*0.6180339887498949,1.0),g2=fmod(j*0.7548776662466927,1.0),u,p;
   switch(f){
    case 0:u=z0;p=g<1/z0?0:u;break;                                  // known lower bound law
    case 1:u=exp(r*log(20));p=g<1/u?0:u;break;                       // limits 1..20, law changes with u, h(u)=1
    case 2:u=1.5+r*3;p=g<fmin(1,1.0/u+.15*sin(40*u))?0:u;break;      // law oscillates with u inside the classes
    case 3:u=pow(1.1,1+(int)(g*18))*(1+.0999*g2);p=g2<.5?0:u;break;  // inside a class small limits give 0, large limits give u
    case 4:u=g<.5?z0:(g<.8?1.05:1000);p=g2<1/z0?0:(u>100?g2*1000:u);break;
    case 5:u=g<.3?z0:(g<.6?3.2:12);p=g2<.35?0:(g2<.6?1:u);break;
    case 6:u=n*(1+g);p=g2<.4?0:(g2<.99?2*g2:u);break;                // no useful limit, few huge jobs
    case 7:u=g<.02?0.3+g*20:(g<.5?2+g:2.3);p=g2*g2*u;break;          // u<1 included, continuous laws
    case 8:u=z0*(g<.5?1:1.2);p=g<.5?(g2<1/z0?0:u):(g2<1/(1.2*z0)?0:u);break;
    default:u=1+9*g*g;p=g2<.42265?0:u; }
   if(p>u)p=u; U[j]=u;P[j]=p; }}
int main(int c,char**v){ n=atoi(v[1]); double eps=atof(v[2]),gam=atof(v[3]); int reps=atoi(v[4]); sd=88172645463325252ULL^(atoll(v[5])*2654435761ULL);
  U=malloc(8*n);P=malloc(8*n);double R=(27+6*sqrt(3))/23,M=1/eps,Mp=(1+eps)*M,del=eps/Mp; int KK=(int)(log(M)/log(1+eps))+3; double*m=malloc(8*n),*smp=malloc(8*n);int*ord=malloc(4*n),*cl=malloc(4*n),*pos=malloc(4*n);char*inS=malloc(n);Ev*E=malloc(sizeof(Ev)*2*n);
  for(int f=0;f<10;f++){ inst(f); for(int j=0;j<n;j++)m[j]=fmin(1+P[j],U[j]); qsort(m,n,8,cd); double s=0,O=0; for(int j=0;j<n;j++){s+=m[j];O+=s;}
   int nc[400]={0},big=0; for(int j=0;j<n;j++){ if(U[j]<1){cl[j]=-1;continue;} big++; cl[j]= U[j]>=M?KK:(int)floor(log(U[j])/log(1+eps)+1e-12); nc[cl[j]]++;}
   int kap=0; for(int q=0;q<=KK;q++)kap+=nc[q]>0; double sum=0,mx=0,sq=0; int Smax=0;
   for(int rep=0;rep<reps;rep++){ for(int j=0;j<n;j++)ord[j]=j; for(int j=n-1;j>0;j--){int k=(int)(rnd()*(j+1)),t=ord[j];ord[j]=ord[k];ord[k]=t;} int seen[400]={0},Sz=0; for(int i=0;i<n;i++)pos[ord[i]]=i;
     static double al[400];static int te[400]; double*buf[1]; (void)buf; for(int i=0;i<n;i++){int j=ord[i],q=cl[j];inS[j]=0; if(q<0)continue; int need= nc[q]>=gam*big? (int)ceil(gam*nc[q]) : nc[q]; if(seen[q]<need){inS[j]=1;Sz++;} seen[q]++;}
     for(int q=0;q<=KK;q++){ if(!nc[q]||nc[q]<gam*big)continue; int k=0; for(int j=0;j<n;j++)if(cl[j]==q&&inS[j])smp[k++]=P[j]; qsort(smp,k,8,cd);
       double Uc=q==KK?INFINITY:fmin(pow(1+eps,q+1),Mp),top=fmin(Uc,Mp),pre=0,a=INFINITY; for(int i=1;i<=k;i++){pre+=smp[i-1]; double z=(k+pre)/i; if(z>=smp[i-1]&&(i==k||z<=smp[i])){a=z;break;}}
       if(a<top){te[q]=1;al[q]=a;} else if(q==KK){te[q]=1;al[q]=Mp;} else {te[q]=0;al[q]=Uc;} }
     // schedule: u<1 first, then S tests, then keys
     double t=0,A=0; int z=0; for(int j=0;j<n;j++)if(cl[j]<0)smp[z++]=U[j]; qsort(smp,z,8,cd); for(int i=0;i<z;i++){t+=smp[i];A+=t;} t+=Sz; int ne=0;
     for(int j=0;j<n;j++){ if(cl[j]<0)continue; if(inS[j])E[ne++]=(Ev){P[j],pos[j],j,2}; else if(!te[cl[j]])E[ne++]=(Ev){al[cl[j]],pos[j],j,0}; else {E[ne++]=(Ev){al[cl[j]],pos[j],j,1}; if(P[j]>al[cl[j]])E[ne++]=(Ev){P[j],pos[j],j,2};} }
     qsort(E,ne,sizeof(Ev),ce); for(int i=0;i<ne;i++){int j=E[i].j; if(E[i].run==0){t+=U[j];A+=t;} else if(E[i].run==2){t+=P[j];A+=t;} else {t+=1; if(P[j]<=E[i].k){t+=P[j];A+=t;}}}
     double r=A/O; sum+=r;sq+=r*r;if(r>mx)mx=r; if(Sz>Smax)Smax=Sz; }
   double Rp=(1+2/Mp)*(R+5*eps)*(1+eps),av=sum/reps; double add=((2*kap*gam*big+kap)*(2*Mp+2)+2*(Mp+1)*Rp+2*del*big)*big;
   printf("n=%d eps=%g gam=%g inst=%d classes=%d |S|<=%d (claim %.0f) mean=%.5f sd=%.5f max=%.5f (mean-R)=%.5f bound_on_G/OPT=%.2f %s\n",n,eps,gam,f,kap,Smax,2*kap*gam*big+kap,av,sqrt(fmax(0,sq/reps-av*av)),mx,av-R,Rp+add/O,(av>Rp+add/O||Smax>2*kap*gam*big+kap)?"VIOLATION":"ok"); }
  return 0;}
