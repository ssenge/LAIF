// Checks written from the statements of 4.7. modes: A pair lemma with any allowed key, B bounds for single pairs, C algorithm RATE, D key lemma.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
#define K 6
static unsigned long long sd; static double rnd(){sd^=sd<<13;sd^=sd>>7;sd^=sd<<17;return (sd>>11)*(1.0/9007199254740992.0);}
static double R; static clock_t t0; static double el(){return (double)(clock()-t0)/CLOCKS_PER_SEC;}
typedef struct{double key;int st;double u,p;}J; // st: 0 untested at key, 1 test at key then run at once if p<=key, 2 sampled (test at 0, run at key p)
// time until the first of two jobs is completed = pair cost; ifirst: job i wins ties
static double dd(J a,J b,int ifirst){ double t=0; int wa=a.st==2,wb=b.st==2; if(wa){t+=1;a.key=a.p;} if(wb){t+=1;b.key=b.p;}
  for(int s=0;s<5;s++){ int A=a.key==b.key?ifirst:a.key<b.key; J*x=A?&a:&b; int*w=A?&wa:&wb;
    if(*w)return t+x->p; if(x->st==0)return t+x->u; t+=1; if(x->p<=x->key)return t+x->p; *w=1; x->key=x->p; } return 1e9;}
typedef struct{int k,big;double l,u[K],p[K],q[K];double al;int un;}C;
static double hh(const C*c,double z){double s=0;for(int a=0;a<c->k;a++)if(c->p[a]<z)s+=c->q[a]*(z-c->p[a]);return s;}
static double inv(const C*c,double v){double lo=0,hi=c->l;for(int i=0;i<55;i++){double m=(lo+hi)/2;if(hh(c,m)>=v)hi=m;else lo=m;}return hi;}
static int pickkey(C*c,double d,double r1,double r2){ // choose an allowed key: root with |h-1|<=d, or the end l with h(l)<=1+d
  double H=hh(c,c->l); int end=H<=1+d, root=H>=1-d; if(c->big==2)root=0; if(!end&&!root)return 0;
  if(root){double lo=fmax(1,inv(c,1-d)),hi=H>=1+d?inv(c,1+d):c->l*(1-1e-12); while(hh(c,hi)>1+d)hi*=1-1e-13; if(lo>=c->l||hi<lo)root=0; else if(!end||r1<.5){c->un=0;c->al= r2<.4?lo:r2<.8?hi:lo+(hi-lo)*rnd();return 1;}}
  if(!end)return 0; c->un=1;c->al=c->l;return 1;}
static J job(const C*c,int a){J x; x.u=c->u[a];x.p=c->p[a];x.key=c->al;x.st=c->un&&!c->big?0:1;return x;}
static void fixc(C*c,double e){double s=0; for(int a=0;a<c->k;a++){ if(c->q[a]<0)c->q[a]=0; s+=c->q[a]; double hi=c->big?1e9:fmin(c->l+e*(1-1e-9),8*(1-1e-12)); if(c->u[a]<c->l)c->u[a]=c->l; if(c->u[a]>hi)c->u[a]=hi; if(c->p[a]<0)c->p[a]=0; if(c->p[a]>c->u[a])c->p[a]=c->u[a];} if(s<=0){c->q[0]=1;s=1;} for(int a=0;a<c->k;a++)c->q[a]/=s;}
static void rc(C*c,double e,int big){ c->k=1+(int)(rnd()*K); c->big=big; double r=rnd(); c->l=big?8:(r<.4?2.3660254:r<.8?R+rnd()*(8-R):R+rnd()); for(int a=0;a<c->k;a++){r=rnd(); c->u[a]=c->l+(big?rnd()*rnd()*30:(r<.5?0:r*e)); r=rnd(); c->p[a]=r<.35?0:r<.7?c->u[a]:r<.8?c->l:rnd()*c->u[a]; c->q[a]=rnd();} fixc(c,e);}
static void mut(C*c,double st,double e){int a=(int)(rnd()*c->k);double r=rnd(); if(r<.4)c->q[a]+=(rnd()-.5)*st; else if(r<.6)c->p[a]+=(rnd()-.5)*4*st; else if(r<.7)c->p[a]=0; else if(r<.8)c->p[a]=c->u[a]; else if(r<.9)c->u[a]+=(rnd()-.5)*(c->big?8:e)*st; else if(!c->big){double o=c->l;c->l=fmin(7.999,fmax(R,c->l+(rnd()-.5)*2*st));for(int b=0;b<c->k;b++){int q=c->p[b]==c->u[b];c->u[b]+=c->l-o;if(q)c->p[b]=c->u[b];}} fixc(c,e);}
static double ex(const C*A,const C*B,int first,double*Em){double e=0,m=0;for(int i=0;i<A->k;i++)for(int j=0;j<B->k;j++){double w=A->q[i]*B->q[j];if(w==0)continue; e+=w*dd(job(A,i),job(B,j),first); m+=w*fmin(fmin(1+A->p[i],A->u[i]),fmin(1+B->p[j],B->u[j]));}*Em=m;return e;}
static void modeA(double d,double e,int bi,int bj,double secs){ double gb=-1e9,m,rat=0; C A,B,X,Y,GA,GB; memset(&GA,0,sizeof GA);GB=GA; long long ev=0,vi=0; t0=clock();
  while(el()<secs){ rc(&A,e,bi);rc(&B,e,bj); if(!pickkey(&A,d,rnd(),rnd())||!pickkey(&B,d,rnd(),rnd()))continue; int f=rnd()<.5; double cur=ex(&A,&B,f,&m)-R*m,st=1;
    for(int z=0;z<500;){ if((++ev&255)==0&&el()>secs)break; X=A;Y=B; if(rnd()<.6)mut(&X,st,e); if(rnd()<.6)mut(&Y,st,e); if(!pickkey(&X,d,rnd(),rnd())||!pickkey(&Y,d,rnd(),rnd())){z++;continue;}
      double E=ex(&X,&Y,f,&m),v=E-R*m; if(v>5.3*d+e+1e-7)vi++; if(E/m>rat)rat=E/m; if(v>cur+1e-12){cur=v;A=X;B=Y;z=0;}else if(++z%100==0)st*=.35; }
    if(cur>gb){gb=cur;GA=A;GB=B;} }
  printf("A delta=%g eps=%g big=%d%d evals=%lld max(E d - R E min)=%.6f allowed=%.6f  (max-eps)/delta=%.3f max ratio=%.5f %s | keys %.4f%s %.4f%s\n",d,e,bi,bj,ev,gb,5.3*d+e,(gb-e)/d,rat,vi?"VIOLATION":"ok",GA.al,GA.un?"end":"root",GB.al,GB.un?"end":"root"); }
static void modeB(long long N){ long long v=0; double mx=0,mg=-1e9; for(long long z=0;z<N;z++){ J x[2]; double l[2]; for(int i=0;i<2;i++){ int big=rnd()<.4; l[i]=big?8:R+(int)(rnd()*20)*(8-R)/20; x[i].u=big?8+(rnd()<.5?rnd():rnd()*50):fmin(7.9999999,l[i]+rnd()*.3); double r=rnd(); x[i].p=r<.2?0:r<.5?x[i].u:r<.6?(double)(int)(rnd()*x[i].u):rnd()*x[i].u; r=rnd(); x[i].key=r<.3?l[i]:r<.5?1+(int)(rnd()*(l[i]-1)):1+rnd()*(l[i]-1); x[i].st= x[i].key==l[i]&&!big?0:1; }
    if(rnd()<.1){x[1]=x[0];} double q=fmin(x[0].p,x[1].p),mm=fmin(fmin(1+x[0].p,x[0].u),fmin(1+x[1].p,x[1].u)); double d0=dd(x[0],x[1],1),d1; J y[2]={x[0],x[1]}; int s=1+(int)(rnd()*3); if(s&1)y[0].st=2; if(s&2)y[1].st=2; d1=dd(y[0],y[1],1);
    double lo=fmax(1,q),hi=fmax(10,2+q); if(d0<lo-1e-9||d1<lo-1e-9||d0>hi+1e-9||d1>hi+1e-9||hi>10+mm+1e-9||d1-d0>9+1e-9)v++; if(d1-d0>mx)mx=d1-d0; if(d0-mm>mg)mg=d0-mm; if(d1-mm>mg)mg=d1-mm; }
  printf("B pairs=%lld max(d-d0)=%.4f (allowed 9) max(d-min m)=%.4f (allowed 10) violations=%lld\n",N,mx,mg,v);}
typedef struct{double k;int o,j,w;}Ev; static int ce(const void*a,const void*b){const Ev*x=a,*y=b;if(x->k!=y->k)return x->k<y->k?-1:1;return x->o-y->o;}
static int cd(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return (x>y)-(x<y);}
static void inst(int f,int n,double eps,double*U,double*P){double z0=(3+sqrt(3))/2;for(int j=0;j<n;j++){double r=(j+.5)/n,g=fmod(j*0.6180339887498949,1),g2=fmod(j*0.7548776662466927,1),u,p; switch(f){
  case 0:u=z0;p=g<1/z0?0:u;break; case 1:u=R+r*(9-R);p=g<1/u?0:u;break; case 2:u=R+eps*((int)(g*30)+g2*.999);p=g2<.42?0:u;break; // inside a class: small limits short, large limits long
  case 3:u=g<.7?z0:20+g2*1000;p=g2<.4227?0:(u>8?u*g2:u);break; case 4:u=9+g*3;p=g2<.125?0:u;break; case 5:u=g<.2?g*8:g<.6?R+g:3+5*g;p=g2*u;break; case 6:u=g<.5?7.9:8.1;p=g2<.13?0:u;break; default:u=1.7+3*r;p=fmod(g+.3*sin(25*u)+1,1)<1/u?0:u;}
  U[j]=u;P[j]=p>u?u:p;}}
static void modeC(int n,double eps,int k,int reps,int pairs){ double*U=malloc(8*n),*P=malloc(8*n),*m=malloc(8*n),*sm=malloc(8*n);int*cl=malloc(4*n),*ord=malloc(4*n),*pos=malloc(4*n);char*in=malloc(n);Ev*E=malloc(sizeof(Ev)*2*n);J*w=malloc(sizeof(J)*n);
  int KC=1+(int)ceil((8-R)/eps); double*al=malloc(8*KC),*dv=malloc(8*KC);int*te=malloc(4*KC),*nc=malloc(4*KC),*seen=malloc(4*KC);
  for(int f=0;f<8;f++){ inst(f,n,eps,U,P); double O=0,s=0,sumR=0,Rm=0,mxr=0,tight=-1e18; for(int j=0;j<n;j++)m[j]=fmin(1+P[j],U[j]); memcpy(sm,m,8*n);qsort(sm,n,8,cd); double pmin=0; for(int j=0;j<n;j++){s+=sm[j];O+=s;}
    int nn=0,used=0,Smax=0,viol=0,skip=0; memset(nc,0,4*KC); for(int j=0;j<n;j++){ if(U[j]<R){cl[j]=-1;continue;} nn++; int c=U[j]>=8?KC-1:(int)floor((U[j]-R)/eps); while(c<KC-1&&R+(c+1)*eps<=U[j]&&R+(c+1)*eps<8)c++; while(c<KC-1&&c>0&&R+c*eps>U[j])c--; cl[j]=c;nc[c]++;} for(int c=0;c<KC;c++)used+=nc[c]>0;
    if(pairs)for(int i=0;i<n;i++)if(cl[i]>=0)for(int j=i+1;j<n;j++)if(cl[j]>=0)pmin+=fmin(m[i],m[j]);
    for(int rep=0;rep<reps;rep++){ for(int z=0;z<2;z++){ for(int j=0;j<n;j++)ord[j]=j; for(int j=n-1;j>0;j--){int q=(int)(rnd()*(j+1)),t=ord[j];ord[j]=ord[q];ord[q]=t;} if(z==0){memset(seen,0,4*KC);int S=0;for(int i=0;i<n;i++){int j=ord[i],c=cl[j];in[j]=c>=0&&seen[c]++<k;S+=in[j];}if(S>Smax)Smax=S;} } for(int i=0;i<n;i++)pos[ord[i]]=i;
      double dmax=0; for(int c=0;c<KC;c++){ if(!nc[c])continue; int q=0;double l=c==KC-1?8:R+c*eps; for(int j=0;j<n;j++)if(cl[j]==c&&in[j])sm[q++]=P[j]; qsort(sm,q,8,cd); double pre=0,a=INFINITY; for(int i=1;i<=q;i++){pre+=sm[i-1];double z=(q+pre)/i;if(z>=sm[i-1]&&(i==q||z<=sm[i])){a=z;break;}} if(a<l){al[c]=a;te[c]=1;}else{al[c]=l;te[c]=c==KC-1;}
        double h=0;for(int j=0;j<n;j++)if(cl[j]==c)h+=fmax(0,al[c]-P[j]);h/=nc[c]; dv[c]=a<l?fabs(h-1):fmax(0,h-1); if(dv[c]>dmax)dmax=dv[c]; }
      int ne=0,q=0;double t=0,A=0; for(int j=0;j<n;j++)if(cl[j]<0)sm[q++]=U[j]; qsort(sm,q,8,cd);for(int i=0;i<q;i++){t+=sm[i];A+=t;} double base=0; (void)base; for(int j=0;j<n;j++)if(cl[j]>=0&&in[j])t+=1;
      for(int j=0;j<n;j++){int c=cl[j];if(c<0)continue; w[j]=(J){al[c],te[c],U[j],P[j]}; if(in[j])E[ne++]=(Ev){P[j],pos[j],j,2};else if(!te[c])E[ne++]=(Ev){al[c],pos[j],j,0};else{E[ne++]=(Ev){al[c],pos[j],j,1};if(P[j]>al[c])E[ne++]=(Ev){P[j],pos[j],j,2};}}
      qsort(E,ne,sizeof(Ev),ce); for(int i=0;i<ne;i++){int j=E[i].j;if(E[i].w==0){t+=U[j];A+=t;}else if(E[i].w==2){t+=P[j];A+=t;}else{t+=1;if(P[j]<=E[i].k){t+=P[j];A+=t;}}}
      sumR+=A/O; if(A/O>mxr)mxr=A/O;
      if(pairs&&q==0){ double sd1=0,sd0=0,own=0,allow=0,corr=0;int S=0; for(int i=0;i<n;i++){S+=in[i];own+=in[i]||te[cl[i]]?1+P[i]:U[i];corr+=(R*m[i]-P[i])/2; for(int j=i+1;j<n;j++){ J x=w[i],y=w[j]; if(in[i])x.st=2; if(in[j])y.st=2; sd1+=dd(x,y,pos[i]<pos[j]); sd0+=(dd(w[i],w[j],1)+dd(w[i],w[j],0))/2; }}
        if(fabs(sd1+own-A)>1e-6*A){viol|=1;} double da=0; for(int c=0;c<KC;c++)for(int c2=c;c2<KC;c2++)if(nc[c]&&nc[c2])da+=(c==c2?.5:1)*nc[c]*(double)nc[c2]*(5.3*fmax(dv[c],dv[c2])+eps);
        allow=R*pmin+da+corr; if(dmax<=1.0/16){ if(sd0>allow+1e-6*A)viol|=2; double g=(sd0-R*pmin-corr)/(nn*(double)nn/2); if(g>tight)tight=g; Rm+=1; } else skip++;
        double sd0p=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)sd0p+=dd(w[i],w[j],pos[i]<pos[j]); if(sd1>sd0p+9.0*S*(n-1)+1e-6)viol|=4; } }
    double L=1e9; for(double d=.001;d<=.0625;d+=.0005)L=fmin(L,5.3*d+eps+40*exp(-k*d*d/17)+20.0*KC*k/nn); double av=sumR/reps;
    printf("C n=%d eps=%g k=%d inst=%d classes=%d |S|<=%d mean=%.5f max=%.5f R+L=%.3f",n,eps,k,f,used,Smax,av,mxr,R+L); if(pairs)printf(" sharp runs=%.0f skipped=%d max excess per pair=%.4f",Rm,skip,tight); printf(" %s\n",viol||av>R+L?"VIOLATION":"ok"); if(viol)printf("  code %d\n",viol); }
  free(U);free(P);free(m);free(sm);free(cl);free(ord);free(pos);free(in);free(E);free(w);}
static void modeD(int N,int k,double d,int reps){ double*P=malloc(8*N),*s=malloc(8*k); for(int f=0;f<6;f++){ double l=f==1?2.4:8; for(int j=0;j<N;j++){double g=(j+.5)/N; P[j]= f==0?(g<.14?0:9):f==1?(g<.45?0:2.4):f==2?(g<.125*(1+1.02*d)?0:8):f==3?9*g:f==4?(g<.2?3.1:9):(g<.125?0:g<.3?7:9);}
   int bad=0; for(int r=0;r<reps;r++){ for(int i=0;i<k;i++){int q=i+(int)(rnd()*(N-i));double t=P[i];P[i]=P[q];P[q]=t;s[i]=P[i];} qsort(s,k,8,cd); double pre=0,a=INFINITY;for(int i=1;i<=k;i++){pre+=s[i-1];double z=(k+pre)/i;if(z>=s[i-1]&&(i==k||z<=s[i])){a=z;break;}} int root=a<l; if(!root)a=l; double h=0;for(int j=0;j<N;j++)h+=fmax(0,a-P[j]);h/=N; if(root?fabs(h-1)>d:h>1+d)bad++; }
   double b=2*exp(-k*d*d/17),fr=(double)bad/reps; printf("D N=%d k=%d delta=%g law=%d failure=%.5f bound=%.5f %s\n",N,k,d,f,fr,b,fr>b+4*sqrt(fmin(b,1)/reps)?"VIOLATION":"ok"); } free(P);free(s);}
int main(int c,char**v){ R=(27+6*sqrt(3))/23; sd=0x9E3779B97F4A7C15ULL^(atoll(v[2])*1099511628211ULL);
  if(v[1][0]=='A')modeA(atof(v[3]),atof(v[4]),atoi(v[5]),atoi(v[6]),atof(v[7])); if(v[1][0]=='B')modeB(atoll(v[3])); if(v[1][0]=='C')modeC(atoi(v[3]),atof(v[4]),atoi(v[5]),atoi(v[6]),atoi(v[7])); if(v[1][0]=='D')modeD(atoi(v[3]),atoi(v[4]),atof(v[5]),atoi(v[6])); return 0;}
