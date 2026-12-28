// Best possible answer (exact DP) of a deterministic algorithm that KNOWS the adversary of Theorem 1.
// State in phase 1: k untested runs, b tests, e long jobs already run. Cost = integral of the number of unfinished jobs.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int c,char**v){ double phi=(1+sqrt(5))/2,u=(1+sqrt(3+2*sqrt(5)))/2,dl=1/phi;
 for(int a=1;a<c;a++){ int n=atoi(v[a]),M=n+1; double*C=malloc(sizeof(double)*M*M*M),best=1e300; int bk=0,bb=0,be=0;
  #define I(k,b,e) ((size_t)(k)*M*M+(size_t)(b)*M+(e))
  for(size_t i=0;i<(size_t)M*M*M;i++)C[i]=1e300; C[I(0,0,0)]=0;
  for(int s=0;s<=n;s++)for(int k=0;k<=s;k++){int b=s-k; for(int e=0;e<=b;e++){ double x=C[I(k,b,e)]; if(x>1e299)continue;
    int left=n-k-e; int end= s>0 && b>=dl*(n-k)-1e-12;
    if(end){ // phase 2: r jobs with p = 0 (test, run), b-e long jobs waiting; shortest first is optimal, runs before are covered by e
      double r=n-k-b,q=b-e,A=x+r*(r+1)/2+q*r+u*q*(q+1)/2; double z=n-b,O=z*(z+1)/2+z*b+u*b*(b+1)/2;
      double Oalt=O; if(A/Oalt<best){best=A/Oalt;bk=k;bb=b;be=e;}
      if(e<b&&x+u*left<C[I(k,b,e+1)])C[I(k,b,e+1)]=x+u*left; continue; }
    if(e<b&&x+u*left<C[I(k,b,e+1)])C[I(k,b,e+1)]=x+u*left;
    if(s<n){ if(x+u*left<C[I(k+1,b,e)])C[I(k+1,b,e)]=x+u*left; if(x+left<C[I(k,b+1,e)])C[I(k,b+1,e)]=x+left; } }}
  printf("n=%d best ALG/OPT=%.6f claimed bound rho-12/n=%.6f n*(rho-best)=%.4f at k=%d b=%d e=%d %s\n",n,best,u-12.0/n,n*(u-best),bk,bb,be,best<u-12.0/n?"VIOLATION":"ok"); free(C);} }
