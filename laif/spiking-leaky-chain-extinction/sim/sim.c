// sim alpha w N runs seed : extinction time (last spike), one step costs O(1)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t s[2]; static inline uint64_t nx(void){uint64_t a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static inline double U(void){return (nx()>>11)*0x1p-53;}
int main(int c,char**v){double al=atof(v[1]),w=atof(v[2]);int N=atoi(v[3]),R=atoi(v[4]);s[0]=atoi(v[5])*0x9E3779B97F4A7C15ull+1;s[1]=88172645463325252ull;for(int i=0;i<50;i++)nx();
 double P[4000];for(int i=0;i<4000;i++)P[i]=pow(al,i);double*Bs=malloc(8*N);long*S=malloc(8*N);double g=w/(1-al);
 for(int r=0;r<R;r++){double B=g;long n=0,last=0;for(int j=0;j<N;j++){S[j]=0;Bs[j]=0;}
  while(1){int j=(int)(U()*N);long a=n-S[j];double u=a<4000?B-P[a]*Bs[j]:B;n++;
   if(u>0&&U()<u){B=al*B+w;S[j]=n;Bs[j]=B;last=n;}else B=al*B;
   if(B<1e-12)break;}
  printf("%ld\n",last);}
}
