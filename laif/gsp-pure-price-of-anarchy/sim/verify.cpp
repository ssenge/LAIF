// Exact branch and bound for the inequalities of PROOF.md. All numbers are integers times 2^-40, every operation is
// rounded outwards, so no floating point enters. usage: verify CASE [part parts]; prints PROVED or the first failing box.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
typedef long long L; typedef __int128 W; const int S=40; const L ONE=1LL<<S;
// every result is checked to be below 2^56 in size (values below 2^16), so products fit into 128 bits.
// Sums are not checked: all summands are checked results, and no expression adds more than about ten of them, so sums stay below 2^60
static L ck(W q){ if(q>((W)1<<56)||q<-((W)1<<56)){ puts("RANGE ERROR"); exit(3);} return (L)q; }
static L fl(W a,W b){ if(b<0){a=-a;b=-b;} W q=a/b; if(a%b!=0&&a<0) q--; return ck(q); }
static L ce(W a,W b){ return -fl(-a,b); }
struct I{ L lo,hi; };
static I K(L n,L d=1){ return {fl((W)n<<S,d),ce((W)n<<S,d)}; }
static I operator+(I a,I b){ return {a.lo+b.lo,a.hi+b.hi}; }
static I operator-(I a,I b){ return {a.lo-b.hi,a.hi-b.lo}; }
static I operator*(I a,I b){ W p[4]={(W)a.lo*b.lo,(W)a.lo*b.hi,(W)a.hi*b.lo,(W)a.hi*b.hi}; W m=p[0],M=p[0]; for(W q:p){m=std::min(m,q);M=std::max(M,q);} return {ck(m>>S),ck(-((-M)>>S))}; }
static I operator/(I a,I b){ if(b.lo<=0){ puts("division by an interval with 0"); exit(2);} W n[4]={a.lo,a.lo,a.hi,a.hi}; L d[4]={b.lo,b.hi,b.lo,b.hi}; L m=0,M=0; for(int i=0;i<4;i++){ L x=fl(n[i]<<S,d[i]),y=ce(n[i]<<S,d[i]); if(!i||x<m)m=x; if(!i||y>M)M=y; } return {m,M}; }
static I mn(I a,I b){ return {std::min(a.lo,b.lo),std::min(a.hi,b.hi)}; }
static I mx(I a,I b){ return {std::max(a.lo,b.lo),std::max(a.hi,b.hi)}; }
static I pt(L a){ return {a,a}; }
static I sq(I a){ if(a.lo>=0) return {ck(((W)a.lo*a.lo)>>S),ck(-((-(W)a.hi*a.hi)>>S))}; return a*a; }
static I srt(I a){ // square root, a>=0
  auto r=[](L v){ if(v<=0) return (L)0; W t=(W)v<<S; L lo=0,hi=1LL<<50; while(hi-lo>1){ L m=lo+(hi-lo)/2; ((W)m*m<=t?lo:hi)=m; } return lo; };
  return {r(a.lo),r(a.hi)+1}; }
static L lnup(L t){ // upper bound of ln(t), t>=1
  L k=0; W m=t; while(m>=2*(W)ONE){ m=(m+1)>>1; k++; }           // rounding up keeps an upper bound
  auto small=[](L m){ I z=(pt(m)-pt(ONE))/(pt(m)+pt(ONE)); I z2=z*z,p=z,s={0,0}; for(int i=0;i<12;i++){ s=s+p*K(2,2*i+1); p=p*z2; } s=s+p*K(4,25); return s.hi; };
  static L ln2=small(2*ONE); return k*ln2+small((L)m); }
static const L HUGE_=1LL<<55, NO=-(1LL<<55);
static I r_, R_, one=pt(ONE);
// upper bound of int_w^u min(1,A/v) dv, all three numbers exact
static L integ(L w,L u,L A){ if(u<=w||A<=0) return 0; L s=0; L from=w; if(A>w){ L e=std::min(u,A); s=e-w; from=e; } if(u>from) s+=(pt(A)*pt(lnup(ce((W)u<<S,from)))).hi; return s; }
typedef std::vector<I> B;
struct P{ I a,e,b,x,w,s,h,wx; };
static bool dead(I v){ return v.hi<=0; }
// upper bound of F3/alpha, F3 = 1+s(a-a^2(1-e))+a w-r(1+a e+a w s): linear in e,s,w, concave in a. Returned value: F3 (not divided)
static L F3up(const P&p){ L best=NO; L mid=p.a.lo+(p.a.hi-p.a.lo)/2; I m=pt(mid); I d={p.a.lo-mid,p.a.hi-mid};
  for(int c=0;c<8;c++){ I e=pt(c&1?p.e.hi:p.e.lo),s=pt(c&2?p.s.hi:p.s.lo),w=pt(c&4?p.w.hi:p.w.lo);
    I v=one+s*(m-m*m*(one-e))+m*w-r_*(one+m*e+m*w*s); I g=s*(one-K(2)*m*(one-e))+w-r_*(e+w*s); best=std::max(best,(v+g*d).hi); } return best; }
static bool setP(const B&z,P&p){ p.a=z[0];p.e=z[1];p.x=z[2];p.w=z[3]; p.b=one-p.a+p.a*p.e; if(p.b.hi<=0) return false; I bm=K(1)/r_; if(p.b.lo>bm.hi) return false; p.b.hi=std::min(p.b.hi,bm.hi);
  p.b.lo=std::max(p.b.lo,(one-p.a).lo);
  I X=p.b*(one-p.a); if(p.x.lo>X.hi) return false; p.x.hi=std::min(p.x.hi,X.hi);
  if(p.w.hi<p.x.lo||p.w.lo>p.b.hi) return false; p.w.lo=std::max(p.w.lo,p.x.lo); p.w.hi=std::min(p.w.hi,p.b.hi); p.x.hi=std::min(p.x.hi,p.w.hi);
  p.s=one/(one-p.x); p.wx=p.w*p.x; p.h=p.wx/(one-p.wx); return true; }
static L G1(const P&p,I y,I D0){ // y already inside [0,wx]; upper bound, NO if impossible
  if(D0.lo<ONE/1000) return (p.h*p.w).hi; /* h w is always valid */ L out=NO; I h=p.h,w=p.w,x=p.x; I phi=y/(one-y);
  auto ok=[&](I pi){ if(pi.lo<0) pi.lo=0; return pi.lo<=p.e.hi && (x+(one-x)*pi).lo<=w.hi; };
  if(ok((D0-p.wx)*w)) out=(h*w).hi;
  if((R_+y).lo<=w.hi) out=std::max(out,(h*(w-R_-y)+phi*R_).hi);
  I kap=(one-D0)/D0; I pi=y*(D0-y)/(one-y); I vt=R_-(kap-one)*y+kap*sq(y); vt=mx(vt,y);
  if(ok(pi)&&vt.lo<=w.hi){ I vl=pt(vt.lo); out=std::max(out,(h*(w-vl)+phi*(vl-y)).hi); }
  return out; }
static L up(const char*c,const B&z){ // upper bound of the case function on the box, NO if the box is empty
  if(!strcmp(c,"A0")){ I a=z[0],b=z[1]; if((a+b).hi<ONE) return NO; I X=b*(one-a); I c1=(one-b)/((one-X)*(r_-b)); if(c1.hi<ONE) return NO; return (one+a*c1*b-r_*mx(a+b,one)).hi; }
  if(c[0]=='C'){ I a=z[0],b=z[1],t=z[2]; I s=a+b; if(s.hi<ONE) return NO; s.lo=std::max(s.lo,ONE); I c0=t*a/r_, d=s-one, ca=t/r_; // c=t alpha/r
    I um=mn(one,mn(b/(one-c0),((one-a)*b+d)/(one-ca))); if(um.hi<b.lo) return NO;
    if(!strcmp(c,"C1")){ L ln=lnup(std::max(ONE,ce((W)um.hi<<S,b.lo))); I u=um; I v=one+a*(one-t)*u+c0*b+t*d/r_*pt(ln)-r_*s; return v.hi; }
    I u=z[3]; if(u.lo>um.hi||u.hi<b.lo) return NO; u.hi=std::min(u.hi,um.hi); u.lo=std::max(u.lo,b.lo); I e=d/a; I den=u-e; I B1=a; if(den.lo>ONE/1000) B1=mn(a,c0*u/den); /* otherwise only a_i <= alpha is used */ B1=mn(B1,(one-r_*b)/(one-b)); if(B1.hi<0) return NO; /* A>=0; c=0 is included */
    return std::min((one+a*(one-t)*u+b*B1-r_*s).hi,(one+a*u-c0*(u-b)-r_*s).hi); }   // second bound: {1,j} fails and a_i>=c
  P p; if(!setP(z,p)) return NO; I a=p.a,b=p.b,x=p.x,w=p.w,h=p.h,s=p.s; I D0=one-(one+h)/r_; I sab=one+a*p.e; I X=b*(one-a);
  L F=F3up(p); auto over=[&](L ex){ return ex<=NO?NO:F+(ex>=0?(pt(ex)*pt(a.hi)).hi:0); }; // alpha*(F3/alpha+extra)
  if(c[0]=='J'){ bool j1=c[1]=='1'; I s3=mn(s,one+h); I lo=mx(mx(srt(x),x/X),w); if(lo.lo>b.hi) return NO; I s2=one/(one-X);
    if(j1){ I y=z[4]; if(y.lo>p.wx.hi) return NO; y.hi=std::min(y.hi,p.wx.hi); L E1=(one+a*(s*b-(s-s3)*lo)-r_*sab).hi; if(E1<0) return E1;
      I KK=(s2-s)*b+(s-s3)*lo; L G=0; I g=w-x/X; if(g.hi>0) G=std::max(G,(h*g).hi);
      L low=std::min((b*(one-s2/r_)+KK/r_).lo,((one-s2/r_)+KK/r_).lo); if(low<=(p.wx*w+p.e).hi) G=std::max(G,(h*w).hi);
      G=std::max(G,G1(p,y,D0)); return std::min(E1,over(G)); }
    I u=z[4]; if(u.hi<w.lo||u.lo>b.hi) return NO; u.lo=std::max(u.lo,w.lo); u.hi=std::min(u.hi,b.hi); I top=mx(lo,u);
    L E1=(one+a*(s*b-(s-s3)*top-(s3-one)*u)-r_*sab).hi; if(E1<0) return E1; I A=x*w+(one-x)*p.e; I KK=(s2-s)*b+(s-s3)*top+(s3-one)*u;
    L low=std::min((b*(one-s2/r_)+KK/r_).lo,((one-s2/r_)+KK/r_).lo); bool c1=low<=A.hi,c2=A.hi>=(D0*w).lo; if(!c1&&!c2) return NO;
    L ex=integ(w.lo,u.hi,A.hi); if(!c2) ex=std::min(ex,std::max(0LL,(A*(u-w)/b).hi)); return std::min(E1,over(ex)); }
  // i=2
  bool b1=!strcmp(c,"B1"); I s3=b1?mn(s,one+h):one; I A2=a*s; if(A2.lo>ONE) return NO;
  if(dead(one-A2*(one-b)-r_*b)||dead(one-(one-A2)*b-a*(s-s3)*w-r_*a)||dead(one+a*(s*b-(s-s3)*w)-r_*sab)) return NO;
  if(b1){ I y=z[4]; if(y.lo>p.wx.hi) return NO; y.hi=std::min(y.hi,p.wx.hi); if(dead(x*(b-w)-R_*w)) return NO; return over(G1(p,y,D0)); }
  I D=z[4]; if(D.hi<=D0.lo) return NO; D.lo=std::max(D.lo,D0.lo); if(D.lo<ONE/1000) return HUGE_; /* no bound claimed for tiny D: the box is split. So the finished run also shows D0>0 under (S) */ I A=x*w+(one-x)*p.e;
  I v=mn(w*(one+x*(one-D)/D),A/D); if(v.hi<w.lo) return NO; L uh=std::min(v.hi,b.hi); if(uh<w.lo) return NO;
  if(dead(x*b+(one-x)*pt(uh)-r_*w)) return NO; I hv={0,v.hi};
  if(!strcmp(c,"B2a")){ L Mw=((r_*D-R_)*pt(v.hi)+h*(pt(v.hi)-w)).hi; if(Mw<0) return NO; L M=D.hi; if(w.lo>0) M=std::min(M,ce((W)Mw<<S,w.lo)); return over((pt(M)*(pt(uh)-pt(w.lo))).hi); }
  I num=h+r_*D-R_; if(num.hi<=0) return NO; L vf=std::min(uh,(pt(v.hi)*num/(h+D)).hi); if(vf<w.lo) return NO;
  // t may exceed the exact end point G/D by one unit 2^-40; there the integrand is below 0 by at most about 2^-40, so the loss is
  // about 2^-80, far below the distance of all accepted bounds from 0 (at least 2e-7 in this case)
  L t=std::min(vf,(A/D).hi); t=std::max(t,w.lo); L ex=(D*(pt(uh)-pt(w.lo))).hi+std::max(0LL,integ(w.lo,t,A.hi)-(pt(D.lo)*(pt(t)-pt(w.lo))).lo); return over(ex); }
static long long cnt=0; static int maxdep=0; static L worst=NO;
static bool rec(const char*c,B&z,int dep,const std::vector<L>&w0){ cnt++; L v=up(c,z); if(v<0){ if(v>worst) worst=v; return true; } maxdep=std::max(maxdep,dep);
  if(dep>90){ printf("%s FAILS at",c); for(I q:z) printf(" [%.6f,%.6f]",q.lo/(double)ONE,q.hi/(double)ONE); printf(" bound %.3e\n",v/(double)ONE); return false; }
  int k=0; double best=-1; for(size_t i=0;i<z.size();i++){ double q=(z[i].hi-z[i].lo)/(double)w0[i]; if(q>best){best=q;k=i;} }
  I o=z[k]; L m=o.lo+(o.hi-o.lo)/2; z[k]={o.lo,m}; if(!rec(c,z,dep+1,w0)) return false; z[k]={m,o.hi}; if(!rec(c,z,dep+1,w0)) return false; z[k]=o; return true; }
int main(int n,char**v){ const char*c=v[1]; int part=0,parts=1; if(n==4&&strcmp(v[2],"r")){ part=atoi(v[2]); parts=atoi(v[3]); }
  // 1.2591334158 < r < 1.2591334159 is proved in PROOF.md, Lemma 1
  r_={K(12591334158LL,10000000000LL).lo,K(12591334159LL,10000000000LL).hi}; R_=r_-one;
  I ab={K(1,5).lo,K(4,5).hi}; B z; // alpha and beta lie in [1-1/r,1/r]
  if(!strcmp(c,"A0")) z={ab,ab}; else if(!strcmp(c,"C1")) z={ab,ab,{0,ONE}}; else if(!strcmp(c,"C2")) z={ab,ab,{0,ONE},{0,ONE}};
  else z={ab,{0,ONE},{0,K(64,100).hi},{0,ab.hi},{0,ONE}};           // alpha, eps, x, w, fifth variable (eps <= beta < 1)
  if(!strcmp(c,"J1")||!strcmp(c,"B1")) z[4].hi=K(52,100).hi;        // y <= w x
  // test mode, for comparison with other programs: "verify CASE points NUM DEN" uses r = NUM/DEN and prints the bound at the points read from stdin
  if(n==5){ r_=K(atoll(v[3]),atoll(v[4])); R_=r_-one; double d; for(;;){ B p=z; for(I&i:p){ if(scanf("%lf",&d)!=1) return 0; L m=(L)(d*ONE); i={m,m+1}; } printf("%.13f\n",up(c,p)/(double)ONE); } }
  if(n==4&&!strcmp(v[2],"r")){ r_=K(atoll(v[3]),1000); R_=r_-one; }   // sanity: "verify CASE r 1240" must fail for the tight cases
  std::vector<L> w0; for(I q:z) w0.push_back(q.hi-q.lo);
  I a0=z[0]; L wd=(a0.hi-a0.lo)/parts; z[0]={a0.lo+wd*part,part==parts-1?a0.hi:a0.lo+wd*(part+1)};
  bool ok=rec(c,z,0,w0); printf("%s part %d/%d %s boxes %lld depth %d largest accepted bound %.3e\n",c,part,parts,ok?"PROVED":"NOT PROVED",cnt,maxdep,worst/(double)ONE); return !ok; }
