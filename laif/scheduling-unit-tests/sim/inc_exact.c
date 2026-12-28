// Exact worst case of INC (written from the algorithm statement only).
// For fixed decisions, F = rho*OPT - ALG is concave on a polyhedron in (u,p); its vertices use only the constants
// 0, w, rho, T_i = phi^2 (1-(i-1/2)/n), so the enumeration below is the exact minimum (plus big values as a ray check).
// Closure: p = w may be short or long; u = T_i may be "at once" or "delayed" for the i-th long job.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static double phi,rho,w; static int n; static double V[64]; static int nv;
static double U[64],P[64]; static int dec[64]; // 0 short,1 at once,2 delayed
static double best=1e300,bestr=0,bU[64],bP[64]; static int bd[64]; static long long cnt;
static int cmp(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return (x>y)-(x<y);}
static void eval(){
  double t=0,A=0,D[64],m[64]; int nd=0;
  for(int j=0;j<n;j++){t+=1; if(dec[j]<2){t+=P[j];A+=t;} else D[nd++]=P[j]; m[j]=fmin(1+P[j],U[j]);}
  qsort(D,nd,8,cmp); for(int k=0;k<nd;k++){t+=D[k];A+=t;}
  qsort(m,n,8,cmp); double s=0,O=0; for(int k=0;k<n;k++){s+=m[k];O+=s;}
  cnt++; double F=rho*O-A; if(A/O>bestr)bestr=A/O;
  if(F<best){best=F;memcpy(bU,U,sizeof U);memcpy(bP,P,sizeof P);memcpy(bd,dec,sizeof dec);}
}
static void rec(int j,int iu,int L){
  if(j==n){eval();return;}
  for(int k=iu;k<nv;k++){ U[j]=V[k];
    P[j]=0;dec[j]=0;rec(j+1,k,L); P[j]=w;rec(j+1,k,L);
    double th=(1-U[j]/(phi*phi))*n+0.5; int i=L+1;
    int once = i<=th+1e-9, del = i>=th-1e-9;
    for(int q=-1;q<=k;q++){ P[j]= q<0? w : V[q];
      if(once){dec[j]=1;rec(j+1,k,L+1);} if(del){dec[j]=2;rec(j+1,k,L+1);} }
  }}
int main(int c,char**v){ n=atoi(v[1]); phi=(1+sqrt(5))/2; rho=(1+sqrt(3+2*sqrt(5)))/2; w=rho-1;
  V[nv++]=rho; for(int i=n;i>=1;i--){double T=phi*phi*(1-(i-0.5)/n); if(T>rho+1e-12)V[nv++]=T;}
  V[nv++]=phi*phi; if(c>2)V[nv++]=atof(v[2]);
  rec(0,0,0);
  printf("n=%d values=%d cases=%lld min(rho OPT-ALG)=%.9f  max ALG/OPT=%.9f rho=%.9f\n",n,nv,cnt,best,bestr,rho);
  for(int j=0;j<n;j++)printf(" (u=%.4f p=%.4f %s)",bU[j],bP[j],bd[j]==0?"short":bd[j]==1?"once":"delay"); puts("");
  return best<-1e-9; }
