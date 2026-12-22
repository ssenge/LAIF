// Longest delay guaranteed by n threshold gates against all edge latencies in 1..L (self-loops: 1).
// Input x fires once at round 0; score = min over latencies of the first firing round of gate n-1 (-1: some latency never fires).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MX 7
#define CAP 160
typedef struct{int n; int w[MX][MX+1]; int b[MX];} Net; // w[v][u], u==n is x
static unsigned long long s; static unsigned rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return s>>11;}
static int L;
static int run(const Net*N,int l[MX][MX+1]){int n=N->n;static unsigned char f[CAP+1][MX+1];memset(f[0],0,MX+1);f[0][n]=1;
 for(int t=1;t<=CAP;t++){f[t][n]=0;for(int v=0;v<n;v++){int p=0;for(int u=0;u<=n;u++)if(N->w[v][u]){int d=u==v?1:l[v][u];if(t>=d&&f[t-d][u])p+=N->w[v][u];}f[t][v]=p>=N->b[v];}
  if(f[t][n-1])return t;}
 return -1;}
static int val(int r){return r<0?0:r;}
static int score(const Net*N,int tries,int*exact){int ev[60],eu[60],m=0,n=N->n;for(int v=0;v<n;v++)for(int u=0;u<=n;u++)if(u!=v&&N->w[v][u]){ev[m]=v;eu[m++]=u;}
 int l[MX][MX+1];for(int v=0;v<MX;v++)for(int u=0;u<=MX;u++)l[v][u]=1;
 double tot=1;for(int i=0;i<m;i++)tot*=L;int best=val(run(N,l));if(!best)return 0;
 if(tot<=tries*40.0||(exact&&tot<=3e7)){if(exact)*exact=1;for(;;){int i=0;while(i<m&&l[ev[i]][eu[i]]==L)l[ev[i]][eu[i]]=1,i++;if(i==m)break;l[ev[i]][eu[i]]++;int r=val(run(N,l));if(r<best){best=r;if(!r)return 0;}}return best;}
 if(exact)*exact=0;
 for(int k=0;k<tries;k++){for(int i=0;i<m;i++)l[ev[i]][eu[i]]=(rnd()&1)?1+rnd()%L:((rnd()&1)?1:L);int c=val(run(N,l));
  for(int j=0;j<12&&c;j++){int i=rnd()%m,o=l[ev[i]][eu[i]];l[ev[i]][eu[i]]=1+rnd()%L;int r=val(run(N,l));if(r<=c)c=r;else l[ev[i]][eu[i]]=o;}
  if(c<best){best=c;if(!c)return 0;}}
 return best;}
static int sg[MX];
static void mut(Net*N){int n=N->n,k=1+rnd()%3;while(k--){int v=rnd()%n;if(rnd()%4==0){N->b[v]=1+rnd()%4;continue;}int u=rnd()%(n+1);int a=rnd()%3==0?0:1+rnd()%3;if(u<n&&sg[u]<0)a=-a;N->w[v][u]=a;}
 if(rnd()%25==0){int u=rnd()%n;sg[u]=-sg[u];for(int v=0;v<n;v++)N->w[v][u]=-N->w[v][u];}}
int main(int c,char**a){int n=atoi(a[1]);L=atoi(a[2]);double sec=atof(a[3]);s=88172645463325252ULL+7919ULL*atoi(a[4]);clock_t t0=clock();int gb=0;long it=0;
 while((double)(clock()-t0)/CLOCKS_PER_SEC<sec){Net N;memset(&N,0,sizeof N);N.n=n;for(int i=0;i<n;i++){sg[i]=1;N.b[i]=1;N.w[i][i?i-1:n]=1;}
  int cur=n;for(long k=0;k<60000&&(double)(clock()-t0)/CLOCKS_PER_SEC<sec;k++,it++){Net M=N;int os[MX];memcpy(os,sg,sizeof os);mut(&M);int r=score(&M,6,0);if(r>=cur||(r>=cur-1&&r>0&&rnd()%60==0)){
    if(r>cur)r=score(&M,300,0);
    if(r>=cur-1&&r>0){N=M;cur=r;if(cur>gb){int ex=0;int r2=score(&M,20000,&ex);if(r2>gb){gb=r2;printf("n=%d L=%d best=%d exact=%d t=%.0fs\n",n,L,gb,ex,(double)(clock()-t0)/CLOCKS_PER_SEC);for(int v=0;v<n;v++){printf("  g%d b=%d:",v,M.b[v]);for(int u=0;u<=n;u++)if(M.w[v][u])printf(" %s%d*%d",u==n?"x":"g",u==n?0:u,M.w[v][u]);puts("");}fflush(stdout);}cur=r2>0?r2:0;if(!cur)break;}continue;}}
   memcpy(sg,os,sizeof os);}}
 printf("END n=%d L=%d best=%d iters=%ld\n",n,L,gb,it);}
