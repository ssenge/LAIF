// independent simulator (unit slots, integer data; state observed inside slot [t,t+1), a non-event time after at least eps service)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define N 40
#define HMAX 60000
typedef struct{int r,k,a[5],h;}Job; // true size a[h]
typedef struct{int n;Job j[N];}Inst;
static unsigned long long S=88172645463325252ULL; static unsigned rnd(){S^=S<<13;S^=S>>7;S^=S<<17;return S>>20;} 
static int R(int n){return n>0?rnd()%n:0;} static double U01(){return (rnd()%1000003)/1000003.0;}
static int M; static void die(const char*s,Inst*I,int t){printf("VIOLATION %s t=%d m=%d\n",s,t,M);for(int i=0;i<I->n;i++){printf(" r=%d [",I->j[i].r);for(int k=0;k<I->j[i].k;k++)printf("%d ",I->j[i].a[k]);printf("] p=%d\n",I->j[i].a[I->j[i].h]);}exit(1);}
static double bestQ; 
// returns score; outputs flow ratio, pointwise ratio
static double run(Inst*I,double*fr,double*pw,double*slack,int tie){
 int n=I->n,st[N],x[N],op[N],key[N],rem[N],P[N],np=0,nq=0,rel=0,on=0,of=0; long FA=0,FO=0; double w=0,sl=-1e9; int low=0,done=0;
 for(int i=0;i<n;i++)st[i]=0; // 0 unreleased 1 Q 2 P 3 done
 int t=0;
 while(1){
  if(np){int j=P[np-1];Job*J=&I->j[j]; if(x[j]==J->a[op[j]]){ if(op[j]==J->h){np--;st[j]=3;on--;done++;}
     else{int d=J->a[op[j]+1]-J->a[op[j]];op[j]++; if(d>key[j]){key[j]=d;np--;st[j]=1;nq++;}}}}
  for(int i=0;i<n;i++)if(I->j[i].r==t){st[i]=1;x[i]=op[i]=0;key[i]=I->j[i].a[0];rem[i]=I->j[i].a[I->j[i].h];nq++;on++;of++;rel++;}
  if(nq&&np<=2*nq-2){int b=-1;for(int i=0;i<n;i++)if(st[i]==1&&(b<0||key[i]<key[b]||(tie&&key[i]==key[b])))b=i;
    if(!np||key[b]<key[P[np-1]]){st[b]=2;nq--;P[np++]=b;}}
  if((on==0)!=(of==0))die("busy mismatch",I,t);
  if(on==0&&rel==n)break;
  if(on!=np+nq||on>3*nq+1)die("3Q+1",I,t);
  if(on){ low=0;for(int i=0;i<n;i++)if(st[i]==1&&key[i]<key[P[np-1]])low++; if(low>1)die("low",I,t);
    for(int i=0;i+1<np;i++)if(key[P[i]]<=key[P[i+1]])die("stack",I,t);
    int o=of; if(nq>(2*M+1)*o+M+1)die("Qbound",I,t); if(on>(6*M+3)*o+3*M+4)die("Jbound",I,t);
    double q=(double)on/o; if(q>w)w=q; double s=on-3.0*o; if(s>sl)sl=s;
    FA+=on;FO+=of;
    x[P[np-1]]++; int b=-1;for(int i=0;i<n;i++)if(st[i]&&rem[i]>0&&I->j[i].r<=t&&(b<0||rem[i]<rem[b]))b=i; if(--rem[b]==0)of--; }
  t++; if(t>HMAX)die("time",I,t);
 }
 *fr=(double)FA/FO;*pw=w;*slack=sl; return 0;}
static void rjob(Job*J,int H,int S0){int s=1+(int)(S0*__builtin_powi(0.5,R(7))*U01()*1.999); J->r=R(3)?R(H+1):0; J->k=M; J->a[0]=s; int g=s; for(int k=1;k<M;k++){int c=R(4),d=c==0?1+R(g):c==1?g:c==2?g+1+R(g):g+1+R(4*g); J->a[k]=J->a[k-1]+d; if(d>g)g=d;} J->h=R(3)?M-1:R(M);}
static void gen(Inst*I,int n,int H,int S0,int type){I->n=n;for(int i=0;i<n;i++)rjob(&I->j[i],H,S0);
 if(type==1){int t=0,s=S0;for(int i=0;i<n;i++){Job*J=&I->j[i];J->r=t;J->a[0]=s;for(int k=1;k<M;k++)J->a[k]=J->a[k-1]+s+R(s+1);J->h=R(4)?M-1:0; if(R(2)){t+=R(2)?s:J->a[M-1]; } s=s*(60+R(40))/100+1;}}
 if(type==2&&M==2){int t=0;double c=2;for(int i=0;i+2<n;i+=3){int L[3][2]={{95,235},{100,180},{103,206}};int rz=131;if(R(2)){rz=178;L[2][0]=80;L[2][1]=160;}for(int k=0;k<3;k++){Job*J=&I->j[i+k];J->r=t+(k==2?(int)(rz*c/4):0);J->a[0]=L[k][0]*c/4+1;J->a[1]=L[k][1]*c/4+2;J->h=R(2);}t+=(int)(300*c/4);c/=1.8;if(c<.1)c=.1;} }
 if(type==3){for(int i=0;i<n;i++){Job*J=&I->j[i];if(i>=n/2){J->r=H/2+(i-n/2);J->a[0]=1;for(int k=1;k<M;k++)J->a[k]=J->a[k-1]+(R(2)?1:50);J->h=0;}else J->r=0;}}}
static void mut(Inst*I,int H,int S0){int c=R(7),i=R(I->n);Job*J=&I->j[i];
 if(c==0)rjob(J,H,S0);else if(c==1)J->r=R(H+1);else if(c==2)J->h=R(M);else if(c==3){J->r+=R(7)-3;if(J->r<0)J->r=0;}
 else if(c==4){int k=R(M),d=1+R(4);if(R(2))d=-d; int lo=k?J->a[k-1]:0; if(J->a[k]+d>lo)for(int q=k;q<M;q++)J->a[q]+=d;}
 else if(c==5&&I->n<N){I->j[I->n++]=*J;}else if(c==6&&I->n>2){I->j[i]=I->j[--I->n];}}
int main(int c,char**v){M=atoi(v[1]);S^=atoll(v[2])*0x9E3779B97F4A7C15ULL;for(int i=0;i<20;i++)rnd();double lim=atof(v[3]);int mode=atoi(v[4]);clock_t s=clock();long cnt=0;double bf=0,bp=0,bs=-1e9;Inst BI;
 while((double)(clock()-s)/CLOCKS_PER_SEC<lim){Inst I,K;int H=5+R(200),S0=2+R(60);gen(&I,3+R(24),H,S0,R(4));double f,p,l;run(&I,&f,&p,&l,cnt&1);cnt++;
  int steps=mode?3000:0;double cur=mode==1?f:mode==2?p+.3*f:l+.3*f;
  double T=.03; for(int q=0;q<steps;q++){if((double)(clock()-s)/CLOCKS_PER_SEC>lim)break;K=I;mut(&K,H,S0);if(R(3)==0)mut(&K,H,S0);double f2,p2,l2;run(&K,&f2,&p2,&l2,cnt&1);cnt++;double z=mode==1?f2:mode==2?p2+.3*f2:l2+.3*f2; if(z>=cur-T*U01()*(1-q/(double)steps)){I=K;cur=z;f=f2;p=p2;l=l2;} if(f2>bf)bf=f2;if(p2>bp){bp=p2;BI=K;}if(l2>bs)bs=l2;}
  if(f>bf)bf=f;if(p>bp){bp=p;BI=I;}if(l>bs)bs=l;}
 printf("m=%d mode=%d runs=%ld maxflow=%.3f maxpoint=%.3f max(|J|-3|J*|)=%.0f\n",M,mode,cnt,bf,bp,bs);
 if(c>5){for(int i=0;i<BI.n;i++){printf(" (%d;",BI.j[i].r);for(int k=0;k<M;k++)printf("%d ",BI.j[i].a[k]);printf(";%d)",BI.j[i].h);}puts("");}}
