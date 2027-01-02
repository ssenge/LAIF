// Direct simulation. argv: kind(c|g) n L Tmul reps seed ; Tmul=0 static, else phase length = Tmul * base
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef uint64_t u;static u s;static inline u rn(){s^=s<<13;s^=s>>7;s^=s<<17;return s*0x2545F4914F6CDD1DULL;}
static inline double U(){return ((rn()>>11)+1)*0x1p-53;}
static inline u below(u k){return (u)(((__uint128_t)rn()*k)>>64);}
int n,L,m,d,b,B0;int leg[40],ell[40],sz[40];int *typ,*aux;// typ 0=h,1=body,2=path,3=clique
int main(int c,char**v){char k=v[1][0];n=atoi(v[2]);L=atoi(v[3]);double tm=atof(v[4]);int reps=atoi(v[5]);s=atoll(v[6])*0x9E3779B97F4A7C15ULL+1;
 typ=malloc(4*n);aux=malloc(4*n);double base;
 if(k=='c'){d=2;base=floor((double)n*n/(64*log(log(n))));}
 else{m=(int)(log2(n)/2+1e-9);int p=1;typ[0]=0;for(int i=1;i<=m;i++){ell[i]=ceil(L/log2(i+1)-1e-9);sz[i]=n>>(i+2);leg[i]=p;
   for(int j=0;j<ell[i]-1;j++){typ[p]=2;aux[p++]=i;}for(int j=0;j<sz[i];j++){typ[p]=3;aux[p++]=i;}}
   B0=p;b=n-p;if(b<n/2){puts("body too small");return 1;}for(;p<n;p++)typ[p]=1;d=b+m;base=floor((double)d*L/2*b/2);}
 int*pi=malloc(4*n);char*seen=malloc(n);double sum=0,sq=0,ph=0;double T=tm>0?floor(tm*base):1e300;
 for(int r=0;r<reps;r++){for(int i=0;i<n;i++)pi[i]=i,seen[i]=0;
  int y=k=='c'?0:leg[1]+ell[1];// static start: a vertex of C_1 other than c_1
  int x=y;seen[x]=1;int left=n-1;double t=0,end=0;int first=1;
  while(left){if(first||t>=end){if(!first||tm>0){if(tm>0){for(int i=n-1;i>0;i--){int j=below(i+1),q=pi[i];pi[i]=pi[j];pi[j]=q;}
      for(y=0;pi[y]!=x;y++);ph++;}}end+=T;first=0;}
   int ny=y;
   if(k=='c'){u q=rn()>>62;t++;if(q==0)ny=y+1==n?0:y+1;else if(q==1)ny=y?y-1:n-1;else continue;}
   else if(typ[y]<=1){u q=below(2*d);t++;if(typ[y]==1){if(q>=(u)b)continue;ny=B0+q;if(ny==y)ny=0;}
     else{if(q>=(u)d)continue;ny=q<(u)b?B0+q:leg[q-b+1];}}
   else{int i=aux[y],c0=leg[i]+ell[i]-1,dg=typ[y]==2?2:(y==c0?sz[i]:sz[i]-1);
     double w=ceil(log(U())/log1p(-(double)dg/(2*d)));if(w<1)w=1;if(t+w>end){t=end;continue;}t+=w;u q=below(dg);
     if(typ[y]==2){if(q)ny=y+1;else ny=y==leg[i]?0:y-1;}
     else{if(y==c0){if(q==(u)sz[i]-1)ny=ell[i]==1?0:y-1;else ny=c0+1+q;}else{ny=c0+q;if(ny>=y)ny++;}}}
   y=ny;x=pi[y];if(!seen[x]){seen[x]=1;left--;}}
  sum+=t;sq+=t*t;}
 double mu=sum/reps;printf("%c n=%d L=%d Tmul=%g d=%d cover=%.5g se=%.2g",k,n,L,tm,d,mu,sqrt((sq/reps-mu*mu)/reps));
 if(k=='c')printf(" /n(n-1)=%.3f",mu/((double)n*(n-1)));else printf(" /(dLn)=%.3f",mu/((double)d*L*n));printf(" phases=%.1f\n",ph/reps);}
