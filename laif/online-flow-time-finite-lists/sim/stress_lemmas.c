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

// ---- proof-step check: data doubled, observation at odd times
#define T 12000
static short ru[T],wh[T]; 
static int stats[8]; // max |X_>k|, u, |X|+u, |R|, groups, W>0 count
static int lem(Inst*I0){Inst I=*I0;int n=I.n;for(int i=0;i<n;i++){I.j[i].r*=2;for(int k=0;k<M;k++)I.j[i].a[k]*=2;}
 int st[N]={0},x[N]={0},op[N]={0},key[N]={0},ent[N]={0},rem[N],P[N],np=0,nq=0,rel=0,on=0,bs=0,score=0;
 for(int t=0;t<T;t++){
  if(np){int j=P[np-1];Job*J=&I.j[j];if(x[j]==J->a[op[j]]){if(op[j]==J->h){np--;st[j]=3;on--;}else{int d=J->a[op[j]+1]-J->a[op[j]];op[j]++;if(d>key[j]){key[j]=d;np--;st[j]=1;nq++;ent[j]=t;}}}}
  if(!on)bs=t;
  for(int i=0;i<n;i++)if(I.j[i].r==t){st[i]=1;key[i]=I.j[i].a[0];rem[i]=I.j[i].a[I.j[i].h];nq++;on++;rel++;ent[i]=t;}
  if(nq&&np<=2*nq-2){int b=-1;for(int i=0;i<n;i++)if(st[i]==1&&(b<0||key[i]<key[b]))b=i;if(!np||key[b]<key[P[np-1]]){st[b]=2;nq--;P[np++]=b;}}
  if(!on&&rel==n)return score;
  if((t&1)&&on){int h[N],l[N],w[N],lab[N],nl=0,o=0,inR[N]={0},Rt=0,sw=0;char U[N]={0},O[N]={0};
   for(int j=0;j<n;j++)if(st[j]){O[j]=rem[j]>0;if(O[j]){o++;l[j]=0;for(int s=I.j[j].r;s<t;s++)if(ru[s]>l[j])l[j]=ru[s];w[j]=st[j]==1?M-1:M;sw+=w[j];if(x[j]>w[j]*l[j])die("y<=wl",&I,t);lab[nl++]=l[j];}
     if(st[j]==1){int m=0;for(int s=ent[j];s<t;s++)if(ru[s]>m)m=ru[s];h[j]=m<key[j]?m:key[j];U[j]=!O[j];if(h[j]<=0)die("h0",&I,t);}}
   lab[nl++]=0;for(int a=0;a<nl;a++)for(int b=a+1;b<nl;b++)if(lab[b]<lab[a]){int z=lab[a];lab[a]=lab[b];lab[b]=z;}
   for(int g=0;g<nl;g++){int lo=lab[g],hi=g+1<nl?lab[g+1]:1<<30;if(lo==hi)continue;int k=0;for(int j=0;j<n;j++)if(U[j]&&h[j]>=lo&&h[j]<hi&&h[j]>k)k=h[j];if(!k)continue;
    long V=0;for(int j=0;j<n;j++)if(O[j]&&l[j]<=lo)V+=(long)w[j]*l[j];
    int X[2][N]={{0}},cx[2]={0},W[2]={0};
    for(int c=0;c<2;c++){int s=bs;for(int q=bs;q<t;q++)if(ru[q]>=k+c)s=q+1;for(int j=0;j<n;j++)if(st[j]==1&&I.j[j].r<s&&h[j]<k+c){X[c][j]=1;cx[c]++;}
     for(int q=s;q<t;q++)if(I.j[wh[q]].r<s)W[c]++;
     long L=0,Rr=W[c];for(int j=0;j<n;j++)if(st[j]&&I.j[j].r>=s){if(O[j])Rr+=x[j];else if(U[j])L+=h[j];}if(L>Rr)die("vol(4)",&I,t);}
    if(W[0]||cx[0]>1)die("(3)",&I,t);
    int u=(W[1]+k-1)/k;if(cx[1]>2||cx[1]+u>M+1)die("(2)",&I,t);
    int R[N]={0},cr=0,H=0;for(int j=0;j<n;j++)if(U[j]&&h[j]==k&&!X[1][j])H++;
    if(H>=u){int q=u;for(int j=0;j<n;j++)if(U[j]){if(X[1][j])R[j]=1;else if(h[j]==k&&q){R[j]=1;q--;}}}
    else for(int j=0;j<n;j++)if(U[j]&&(h[j]==k||X[0][j]))R[j]=1;
    long L=0;for(int j=0;j<n;j++)if(U[j]){cr+=R[j];inR[j]|=R[j];if(!R[j]&&h[j]<=k)L+=h[j];}
    if(cr>M+1)die("|R|",&I,t);if(L>V)die("claim(5)",&I,t);
    if(cx[1]>stats[0])stats[0]=cx[1];if(u>stats[1])stats[1]=u;if(cx[1]+u>stats[2])stats[2]=cx[1]+u;if(cr>stats[3])stats[3]=cr;if(L)stats[4]++;
    int sc=10*(cx[1]+u)+5*cr+(L>0); if(sc>score)score=sc;}
   int rest=0;for(int j=0;j<n;j++)if(U[j]&&!inR[j])rest++;if(rest>sw)die("Abel(6)",&I,t);if(rest>stats[5])stats[5]=rest;
   if(nq>(2*M+1)*o+M+1)die("Q",&I,t);}
  if(on){int y=P[np-1];ru[t]=key[y];wh[t]=y;x[y]++;int b=-1;for(int i=0;i<n;i++)if(st[i]&&rem[i]>0&&(b<0||rem[i]<rem[b]))b=i;rem[b]--;}else ru[t]=0;}
 return score;}
static double opsrpt(Inst*I){int n=I->n,x[N]={0},op[N]={0},rem[N],s1=0,s2=0;long A=0,B=0;for(int i=0;i<n;i++)rem[i]=I->j[i].a[I->j[i].h];
 for(int t=0;;t++){int b=-1,c=-1,f=0,on=0,of=0;for(int i=0;i<n;i++){if(I->j[i].r>t){f=1;continue;}if(op[i]<=I->j[i].h){on++;if(b<0||I->j[i].a[op[i]]-x[i]<I->j[b].a[op[b]]-x[b])b=i;}if(rem[i]>0){of++;if(c<0||rem[i]<rem[c])c=i;}}
  if(!on&&!of&&!f)return (double)A/B;A+=on;B+=of;if(b>=0){x[b]++;if(x[b]==I->j[b].a[op[b]])op[b]++;}if(c>=0)rem[c]--;}}
static void fixgap(Inst*I){for(int i=0;i<I->n;i++){Job*J=&I->j[i];int g=J->a[0];for(int k=1;k<M;k++){if(J->a[k]-J->a[k-1]<g)J->a[k]=J->a[k-1]+g;g=J->a[k]-J->a[k-1];}}}
int main(int c,char**v){M=atoi(v[1]);S^=atoll(v[2])*0x9E3779B97F4A7C15ULL;for(int i=0;i<20;i++)rnd();double lim=atof(v[3]);int mode=atoi(v[4]);clock_t s=clock();long cnt=0;double best=0;
 if(M==2&&!mode){Inst E;E.n=8;for(int i=0;i<8;i++){Job*J=&E.j[i];J->k=2;J->h=1;J->r=i<2?0:2;J->a[0]=i==0?2:i==1?3:1;J->a[1]=i==0?6:i==1?103:101;}printf("preprint endpoint example score %d\n",lem(&E));}
 while((double)(clock()-s)/CLOCKS_PER_SEC<lim){Inst I,K;int H=5+R(60),S0=2+R(20);gen(&I,4+R(14),H,S0,R(4)==0?3:R(2));if(mode)fixgap(&I);double cur=mode?opsrpt(&I):lem(&I);cnt++;
  for(int q=0;q<800;q++){K=I;mut(&K,H,S0);if(R(2))mut(&K,H,S0);if(mode)fixgap(&K);double z=mode?opsrpt(&K):lem(&K);cnt++;if(z>best)best=z;if(mode&&z>M+1e-12)die("ThmB",&K,0);if(z>=cur-(mode?.01:(R(20)?0:5))){I=K;cur=z;}if((double)(clock()-s)/CLOCKS_PER_SEC>lim)break;}}
 if(mode)printf("ThmB m=%d runs=%ld max ratio %.3f\n",M,cnt,best);else printf("lemmas m=%d runs=%ld max |X2|=%d u=%d |X2|+u=%d |R|=%d uncharged-rest=%d (nontrivial groups %d)\n",M,cnt,stats[0],stats[1],stats[2],stats[3],stats[5],stats[4]);}
