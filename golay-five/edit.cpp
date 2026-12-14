// Exact bounded edits of a layered CSS preparation, with rank pruning.
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <cassert>
#include <cstdint>
using namespace std;
using U=unsigned;
struct Gate {int l,a,b;};
struct Basis {
 U t[12]={}; int rank=0;
 void add(U u){
   while(u){int j=__builtin_ctz(u);if(t[j])u^=t[j];else{t[j]=u;++rank;break;}}
 }
 bool has(U u) const {
   while(u){int j=__builtin_ctz(u);if(!t[j])return false;u^=t[j];}return true;
 }
};
constexpr U ALL=(1u<<23)-1;
U initX[23],initZ[23],freewire[5],forbid[5][23];
Gate g[64],extra[24]; int n,limit,mode,cap=44;
long long tested=0,searched=0,expanded=0,counts[25]={};
uint64_t dropped;
struct State{
 U x[6][23],z[6][23],r[12]; Basis col;
 void fill(){
  copy_n(initX,23,x[0]);copy_n(initZ,23,z[5]);
  for(int l=0;l<5;l++){
   copy_n(x[l],23,x[l+1]);copy_n(z[5-l],23,z[4-l]);
   for(int i=0;i<n;++i)if(!(dropped>>i&1)){
    auto [m,a,b]=g[i];if(m==l)x[l+1][b]^=x[l][a];
    if(m==4-l)z[4-l][a]^=z[5-l][b];
   }
  }
  fill_n(r,12,0);
  for(int i=0;i<23;i++){
   for(U u=initZ[i];u;u&=u-1)r[__builtin_ctz(u)]^=x[5][i];
  }
 }
};
void found(int k){
 printf("FOUND %d gates\n",n-__builtin_popcountll(dropped)+k);
 for(int l=0;l<5;l++){
  for(int i=0;i<n;i++)if(!(dropped>>i&1)&&g[i].l==l)printf("%d %d %d\n",l,g[i].a,g[i].b);
  for(int i=0;i<k;i++)if(extra[i].l==l)printf("%d %d %d\n",l,extra[i].a,extra[i].b);
 }
 fflush(stdout);exit(0);
}
void search(const State& st,int left,int k,int start,int minA){
 ++expanded;
 Basis rows,cols;
 for(int i=0;i<12;i++)rows.add(st.r[i]);
 if(rows.rank>left)return;
 if(!rows.rank)found(k);
 bool tight=rows.rank==left;
 if(tight){
   // The syndrome columns are the pivot columns of the 12 by 11 residual.
   for(int j=0;j<11;j++)if(rows.t[j]){
    U u=0;for(int i=0;i<12;i++)u|=((st.r[i]>>j)&1)<<i;cols.add(u);
   }
 }
 int avail=0;for(int l=start;l<5;l++)avail+=__builtin_popcount(freewire[l])/2;
 if(avail<rows.rank)return;
 for(int l=start;l<5;l++){
  U ctr=freewire[l],tgt=ctr;
  if(l==start)ctr&=ALL<<minA;
  if(tight)for(U s=tgt;s;s&=s-1){
    int i=__builtin_ctz(s);
    if(!cols.has(st.z[l+1][i]))tgt^=1u<<i;
  }
  if(!tgt)continue;
  for(U aa=ctr;aa;aa&=aa-1){
   int a=__builtin_ctz(aa);U sig=st.x[l][a];
   if(!sig||(tight&&!rows.has(sig)))continue;
   for(U bb=tgt&~(1u<<a)&~forbid[l][a];bb;bb&=bb-1){
    int b=__builtin_ctz(bb);U syn=st.z[l+1][b];
    if(!syn&&tight)continue;
    int lower=0;
    State next;
    Basis rb;
    for(int i=0;i<12;i++){
      next.r[i]=st.r[i]^((syn>>i&1)?sig:0);
      rb.add(next.r[i]);
      if(rb.rank>=left){lower=1;break;}
    }
    if(lower)continue;
    extra[k]={l,a,b};
    if(!rb.rank)found(k+1);
    memcpy(next.z,st.z,sizeof st.z);
    memcpy(next.x,st.x,sizeof st.x);
    U change=1u<<b;
    for(int j=l+1;j<5;++j){
     for(U u=change;u;u&=u-1)next.x[j][__builtin_ctz(u)]^=sig;
     for(int i=0;i<n;i++)if(g[i].l==j&&!(dropped>>i&1))
        change^=((change>>g[i].a)&1)<<g[i].b;
    }
    U mask=(1u<<a)|(1u<<b);freewire[l]^=mask;
    search(next,left-1,k+1,l,a+1);
    freewire[l]^=mask;
   }
  }
 }
}
void rec(int i,int delta){
 if(delta){
   for(;i<=n-delta;++i){
    dropped|=1ull<<i;auto [m,a,b]=g[i];freewire[m]^=(1u<<a)|(1u<<b);
    rec(i+1,delta-1);
    freewire[m]^=(1u<<a)|(1u<<b);dropped^=1ull<<i;
   }return;
 }
 ++tested;State st;st.fill();Basis B;for(U u:st.r)B.add(u);counts[B.rank]++;
 if(B.rank>limit||B.rank<mode)return;
 ++searched;search(st,limit,0,0,0);
}
int main(int argc,char**argv){
 if(argc!=2 || argv[1][0]<'0' || argv[1][0]>'6' || argv[1][1]){
  fprintf(stderr,"Usage: edit REMOVALS (0 to 6) < seed.in\n");return 2;
 }
 int d=argv[1][0]-'0';
 for(int i=0;i<11;i++){
  int j;if(scanf("%d",&j)!=1 || j<0 || j>=23 || initX[j])return 2;
  initX[j]=1u<<i;
 }
 for(int j=0;j<12;j++)for(int k=0;k<23;k++)if((3189u<<j)>>k&1)initZ[k]|=1u<<j;
 fill_n(freewire,5,ALL);
 int l,a,b,read;
 while((read=scanf("%d%d%d",&l,&a,&b))!=EOF){
  if(read!=3 || l<0 || l>5 || a<0 || a>=23 || b<0 || b>=23 || a==b)return 2;
  if(l==5)continue;
  if(!(freewire[l]>>a&1) || !(freewire[l]>>b&1))return 2;
  g[n++]={l,a,b};freewire[l]^=(1u<<a)|(1u<<b);forbid[l][a]|=1u<<b;
 }
 if(n!=40 && n!=45)return 2;
 limit=cap-n+d;if(limit<0)return 2;
 rec(0,d);
 printf("removed=%d add<=%d min_rank=%d subsets=%lld searched=%lld nodes=%lld counts:",d,limit,mode,tested,searched,expanded);
 for(int i=0;i<=11;i++)printf(" %lld",counts[i]);puts("");
}
