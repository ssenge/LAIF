// Eight-bag rule for the proportional knapsack with removal, target sum 5.864 (fill 0.733; rounded constants, PROOF.md has the exact ones). Exact integers, sizes e/N.
// mode "bfs N cap": all item sequences until the common stop; mode "ann N sec seed": annealing for the smallest margin.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std; typedef vector<int> VI; typedef long long ll; int N;
enum Ph{EMPTY,LIGHTS,HEAVIES,ONE,BRIDGE,PAIRS,PROT};
struct St{ Ph ph=EMPTY; int h=0,k=0,g=0,x=0,w=0,y=0,v0=0; int om=0,g2=0,arr=0; VI L; VI bag[8]; VI tiny; ll T=0; bool stop=false; ll total=0; };
bool big(int e){return 2*e>N;} int sum(const VI&v){int s=0;for(int e:v)s+=e;return s;}
int offer(const VI&b,int e){ VI p=b; p.push_back(e); int n=p.size(),best=0; for(int s=0;s<(1<<n);s++){int t=0;for(int i=0;i<n;i++)if(s>>i&1)t+=p[i]; if(t<=N)best=max(best,t);} return best; }
struct Rec{ double m=9; string what; }; // smallest margin (value / target)
void setbags(St&s){ auto put=[&](int i,VI a,VI b,VI c,VI d){ s.bag[i]=a;s.bag[i+1]=b;s.bag[i+2]=c;s.bag[i+3]=d; }; int n=s.L.size(); VI mn,mx; if(n){ mn=n==1?VI{s.L[0]}:VI{s.L[0],s.L[1]}; mx=n==1?mn:VI{s.L[n-2],s.L[n-1]}; }
  bool high=10000LL*s.k>=6821LL*N; int g=high?s.k:s.h;
  switch(s.ph){ case EMPTY: break; case LIGHTS: put(0,mn,mx,mn,mx); put(4,mn,mx,mn,mx); break; case HEAVIES: put(0,{s.h},{g},{s.h},{s.h}); put(4,{s.h},{g},{s.h},{s.h}); break;
    case ONE: put(4,{s.h},{g},{s.x},{s.x}); put(0,{s.h},{g},{s.x},{s.x}); if(high&&10000LL*s.x<4162LL*N){ if(s.arr){ put(0,{s.h},{s.k},{s.x},{s.k}); put(4,{s.h},{s.h},{s.x},{s.x}); } else put(0,{s.h},{s.k},{s.x},{s.h}); } break;
    case BRIDGE: put(0,{s.h},{s.g},{s.x,s.w},{s.w}); put(4,{s.h},{s.g2},{s.x,s.w},{s.x,s.w}); break;
    case PAIRS: { put(4,{s.h},{s.g2},mn,mx); VI l=s.L; if(s.om) l.erase(find(l.begin(),l.end(),s.om)); int q=l.size(); put(0,{s.h},{s.g},mn,VI{l[q-2],l[q-1]}); break; }
    case PROT: put(0,{s.h},{s.g},{s.x,s.y},{s.w}); put(4,{s.h},{s.g2},{s.x,s.y},{s.x,s.y}); break; } }
// returns name of a violated claim or ""
string step(St&s,int e,Rec&hole,Rec&skip){ if(1000LL*e>=733LL*N){ s.stop=true; s.total=8LL*e; return ""; }
  if(1000LL*e<=267LL*N){ s.tiny.push_back(e); s.T+=e; }
  else { ll P=0; for(auto&b:s.bag) P+=offer(b,e); bool H=big(e); const char*c=nullptr; St o=s; auto ins=[&]{ s.L.insert(upper_bound(s.L.begin(),s.L.end(),e),e); }; auto hk=[&]{ s.h=min(s.h,e); s.k=max(s.k,e); };
    switch(s.ph){ case EMPTY: if(H){s.ph=HEAVIES;s.h=s.k=e;} else {s.ph=LIGHTS;s.L={e};} break;
      case LIGHTS: if(!H){ if(s.L.size()>=2&&s.L[0]+s.L[1]+e<=N) c="lights:triple"; else ins(); } else if(e+s.L[0]<=N) c="lights:heavy fits"; else if(s.L.size()==1){ s.ph=ONE; s.x=s.L[0]; s.h=s.k=e; } else { s.ph=PAIRS; s.h=s.g=s.g2=e; } break;
      case HEAVIES: if(H) hk(); else if(e+s.h<=N) c="heavies:light fits"; else { s.ph=ONE; s.x=e; s.L={e}; } break;
      case ONE: if(H){ if(e+s.x<=N) c="one:heavy fits"; else { bool lo=10000LL*s.k<6821LL*N; hk(); if(lo&&10000LL*s.k>=6821LL*N) s.arr=1; } } else if(e+s.h<=N) c="one:light fits h"; else { bool high=10000LL*s.k>=6821LL*N; s.g=s.g2=high?s.k:s.h; ins(); if(high&&10000LL*s.x<4162LL*N){ if(s.arr) s.g2=s.h; s.ph=BRIDGE; s.w=e; } else s.ph=PAIRS; } break;
      case BRIDGE: if(H){ if(e+s.w<=N) c="bridge:heavy fits w"; else if(e+s.x<=N){ s.ph=PROT; s.y=s.v0=e; } else s.h=min(s.h,e); } else if(s.x+s.w+e<=N) c="bridge:triple"; else if(e+s.h<=N) c="bridge:light fits h"; else { ins(); s.ph=PAIRS; s.om=s.x; } break;
      case PAIRS: if(H){ if(e+s.L[0]<=N) c="pairs:heavy fits"; else s.h=min(s.h,e); } else if(s.L[0]+s.L[1]+e<=N) c="pairs:triple"; else if(e+s.h<=N) c="pairs:light fits h"; else ins(); break;
      case PROT: if(!H) c="prot:light"; else if(e+s.w<=N) c="prot:heavy fits w"; else if(e+s.x<=N) s.y=max(s.y,e); break; }
    if(c){ double m=1000.0*P/(5864.0*N); if(m<hole.m) hole={m,c}; if(1000*P<5864LL*N) return string("NO STOP ")+c; }
    if(1000*P>=5864LL*N){ s.stop=true; s.total=P; return ""; }
    setbags(s); for(int i=0;i<8;i++){ VI p=o.bag[i]; p.push_back(e); for(int z:s.bag[i]){ auto it=find(p.begin(),p.end(),z); if(it==p.end()) return "NOT LOCAL"; p.erase(it); } if(sum(s.bag[i])>N) return "OVERFULL"; } }
  bool sk=false; for(auto&b:s.bag) if(sum(b)+s.T>N) sk=true; s.total=0; VI t=s.tiny; sort(t.rbegin(),t.rend()); for(auto&b:s.bag){ int l=sum(b); for(int z:t) if(l+z<=N) l+=z; s.total+=l; }
  if(sk){ double m=1000.0*s.total/(5864.0*N); if(m<skip.m) skip={m,"phase "+to_string(s.ph)}; if(1000*s.total<5864LL*N) return "SKIP WITHOUT STOP phase "+to_string(s.ph); s.stop=true; }
  else if(1000*s.total>=5864LL*N) s.stop=true;
  return ""; }
typedef vector<unsigned long long> BS; void add(BS&b,int e){ int ws=e>>6,bs=e&63; for(int i=(int)b.size()-1;i>=ws;i--){ auto v=b[i-ws]<<bs; if(bs&&i>ws) v|=b[i-ws-1]>>(64-bs); b[i]|=v; } } int top(const BS&b){ int o=N; while(!(b[o>>6]>>(o&63)&1)) o--; return o; }
int main(int c,char**v){ N=atoi(v[2]); Rec hole,skip,live; int bad=0; auto say=[&](const string&why,const VI&q){ if(bad++<10){ printf("VIOLATION N %d %s :",N,why.c_str()); for(int e:q) printf(" %d",e); puts(""); } };
  if(!strcmp(v[1],"bfs")){ size_t cap=atoll(v[3]); struct Nd{St s;BS b;VI q;}; vector<Nd> cur(1),nx; cur[0].b=BS(N/64+1); cur[0].b[0]=1; set<string> seen; mt19937 rg(1); bool exact=true; size_t tot=0; int lev=0; map<int,ll> phc;
    while(cur.size()&&lev<60&&tot<20*cap){ nx.clear(); lev++; for(auto&n:cur) for(int e=1;1000LL*e<733LL*N;e++){ Nd m; m.s=n.s; m.q=n.q; m.q.push_back(e); string w=step(m.s,e,hole,skip); if(w.size()){ say(w,m.q); continue; } if(m.s.stop){ if(1000*m.s.total<5864LL*N) say("STOP TOO LOW",m.q); continue; }
        m.b=n.b; add(m.b,e); int o=top(m.b); double r=1000.0*m.s.total/(5864.0*o); if(r<live.m) live={r,"phase "+to_string(m.s.ph)}; if(1000*m.s.total<5864LL*o) say("LIVE BELOW TARGET phase "+to_string(m.s.ph),m.q);
        string key; auto pi=[&](int z){ key.append((char*)&z,2); }; pi(m.s.ph);pi(m.s.h);pi(m.s.k);pi(m.s.g);pi(m.s.x);pi(m.s.w);pi(m.s.y);pi(m.s.v0);pi(m.s.om);pi(m.s.g2);pi(m.s.arr); for(auto&b:m.s.bag){ for(int z:b) pi(z); pi(-1);} for(int z:m.s.L) pi(z); pi(-1); VI t=m.s.tiny; sort(t.begin(),t.end()); for(int z:t) pi(z); key.append((char*)m.b.data(),8*m.b.size());
        if(!seen.insert(key).second) continue; phc[m.s.ph]++; tot++; nx.push_back(move(m)); }
      if(nx.size()>cap){ exact=false; shuffle(nx.begin(),nx.end(),rg); nx.resize(cap); } cur.swap(nx); }
    if(cur.size()) exact=false; printf("BFS N %d %s violations %d states %zu levels %d live %.5f (%s) nostop-case %.5f (%s) skip %.5f (%s) phases",N,exact?"complete":"sampled",bad,tot,lev,live.m,live.what.c_str(),hole.m,hole.what.c_str(),skip.m,skip.what.c_str()); for(auto&p:phc) printf(" %d:%lld",p.first,p.second); puts(""); return 0; }
  double sec=atof(v[3]); mt19937_64 r(atoll(v[4])); auto U=[&]{return uniform_real_distribution<double>(0,1)(r);}; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; map<string,pair<double,VI>> best; ll ev=0;
  // value of a sequence for one kind of claim (0 live, 1 stop cases, 2 first skip)
  auto eval=[&](const VI&q,int kind){ ev++; St s; Rec h,k; double lv=9; string lw; static thread_local vector<int> ss; ss.assign(1,0); int o=0; VI p; for(int e:q){ p.push_back(e); string w=step(s,e,h,k); if(w.size()){ say(w,p); break; } if(s.stop) break; size_t m=ss.size(); for(size_t i=0;i<m;i++) if(ss[i]+e<=N){ ss.push_back(ss[i]+e); o=max(o,ss[i]+e);} double z=1000.0*s.total/(5864.0*o); if(1000*s.total<5864LL*o) say("LIVE BELOW TARGET",p); if(z<lv){lv=z;lw="live phase "+to_string(s.ph);} }
    Rec a=kind==0?Rec{lv,lw}:kind==1?h:k; if(a.what.size()){ string key=(kind==1?"stop ":kind==2?"skip ":"")+a.what; auto it=best.find(key); if(it==best.end()||a.m<it->second.first) best[key]={a.m,p}; } return a.m; };
  double cr[]={.733,.267,.6821,.4162,.5,1./3,2./3}; int hi=(int)ceil(.733*N)-1; auto item=[&](const VI&q){ double u=U(); if(u<.35) return (int)(cr[r()%7]*N)+(int)(r()%5)-2; if(u<.6&&q.size()){ int z=N; int n=1+r()%2; for(int i=0;i<n;i++) z-=q[r()%q.size()]; return z+(int)(r()%5)-2; } if(u<.7&&q.size()) return q[r()%q.size()]; if(u<.8) return (int)(1+r()%(3*N/11)); return (int)(N/4+r()%(N/2)); }; auto cl=[&](int e){return min(max(e,1),hi);};
  while(el()<sec){ int kind=r()%3; VI q; int n=2+r()%6; for(int i=0;i<n;i++) q.push_back(cl(item(q))); double cv=eval(q,kind); int K=3000; for(int i=0;i<K;i++){ VI z=q; double u=U(); int j=r()%z.size(); int d=(int)pow(10,U()*log10(N/5.)); if(r()&1) d=-d; if(u<.4) z[j]=cl(z[j]+d); else if(u<.5){ int l=r()%z.size(); z[j]=cl(z[j]+d); z[l]=cl(z[l]-d); } else if(u<.65) z[j]=cl(item(z)); else if(u<.82&&z.size()<12) z.insert(z.begin()+r()%(z.size()+1),cl(item(z))); else if(u<.93&&z.size()>1) z.erase(z.begin()+j); else swap(z[j],z[r()%z.size()]); double nv=eval(z,kind); double tmp=.02*(1-(double)i/K)+1e-6; if(nv<=cv||U()<exp((cv-nv)/tmp)){ q=z; cv=nv; } } }
  printf("ANN N %d seed %s violations %d evaluations %lld\n",N,v[4],bad,ev); for(auto&b:best){ printf("  %.6f %s :",b.second.first,b.first.c_str()); for(int e:b.second.second) printf(" %d",e); puts(""); } }
