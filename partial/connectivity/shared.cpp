// Test the rank-sum coefficients of all two-colourings for all probe pairs.
#include <cstdint>
#include <cstdlib>
#ifdef NDEBUG
#error Enable C++ assertions for these checks
#endif
#include <vector>
#include <array>
#include <unordered_map>
#include <cstdio>
#include <cassert>
#include <algorithm>
using namespace std;
using U=uint32_t;
using I=int64_t;
struct Part {uint16_t dest[28]; U pairs; int rank;};
Part p[4140];
int n,m,K,edges[28],kinds;
int id[8][8],a[28],b[28];
I hist[16][28][28],coll[16],freq[4140];
vector<pair<int,int>> mixed;
vector<U> mixcount(4140*4140);
int full;
void init(){
 K=0;
 for(int y=1;y<n;y++)for(int x=0;x<y;x++){
  id[x][y]=id[y][x]=K;a[K]=x;b[K]=y;++K;
 }
 unordered_map<U,int> lookup;
 vector<array<int,8>> states;
 auto push=[&](array<int,8> v){
   U key=0;for(int j=0;j<n;j++)key=8*key+v[j];
   auto r=lookup.emplace(key,(int)states.size());
   if(r.second)states.push_back(v);
   return r.first->second;
 };
 push({0,1,2,3,4,5,6,7});
 for(int j=0;j<(int)states.size();j++){
  auto s=states[j];Part& u=p[j];
  u.rank=0;u.pairs=0;
  for(int i=0;i<n;i++)u.rank+=s[i]!=i;
  if(u.rank==n-1)full=j;
  for(int i=0;i<K;i++){
   int x=s[a[i]],y=s[b[i]];
   if(x==y)u.pairs|=1u<<i;
   if(x>y)swap(x,y);
   auto t=s;for(int w=0;w<n;w++)if(t[w]==y)t[w]=x;
   u.dest[i]=push(t);
  }
 }
 kinds=states.size();assert(kinds<=4140);
}
I done;
void visit(int i,int r,int s,I mass){
 if(r==full&&s==full){done+=mass<<(m-i);return;}
 if(i==m){
  done+=mass;
  if(r==full||s==full){freq[r==full?s:r]+=mass;return;}
  if(r>s)swap(r,s);
  U& x=mixcount[r*kinds+s];
  if(!x)mixed.emplace_back(r,s);
  x+=mass;
  return;
 }
 int e=edges[i],u=p[r].dest[e],v=p[s].dest[e];
 if(u==r&&v==s)visit(i+1,r,s,2*mass);
 else{visit(i+1,u,s,mass);visit(i+1,r,v,mass);}
}
I coefshared[17][8][8][8][2];
void add(int r,int s,I mass){
 int k=p[r].rank+p[s].rank;
 U x=p[r].pairs,y=p[s].pairs;
 for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(v!=u){
  int i=id[u][v];
  int xa=x>>i&1,ya=y>>i&1;
  for(int w=0;w<n;w++)if(w!=u&&w!=v){
    int j=id[u][w],h=id[v][w];
    int xb=x>>j&1,yb=y>>j&1;
    int j1=(!xa)&&(x>>h&1),j2=(!ya)&&(y>>h&1);
    int D=(xa-ya)*(xb-yb),T=xa*j2+ya*j1;
    coefshared[k][u][v][w][0]+=mass*(D-T);
    coefshared[k][u][v][w][1]+=mass*(D+T);
    coefshared[k+1][u][v][w][1]+=mass*(2*(j1+j2)-D-T);
  }
 }
}
// Exact canonical code, independent of the graph generation package.
// Order vertices by degree, minimizing over all ties.
#include <set>
set<pair<int,U>> seen;
I labelled=0;
void check_graph(){
  int deg[8]={};
  U adj[8]={},reachable=1;
  for(int j=0;j<m;j++){
    int u=a[edges[j]],v=b[edges[j]];
    assert(u!=v && !(adj[u]>>v&1));
    adj[u]|=1u<<v;adj[v]|=1u<<u;
    deg[u]++;deg[v]++;
  }
  for(int j=0;j<n;j++)for(int u=0;u<n;u++)if((reachable>>u)&1)reachable|=adj[u];
  assert(reachable==(1u<<n)-1);
  int order[8]={0,1,2,3,4,5,6,7};
  sort(order,order+n,[&](int i,int j){return make_pair(deg[i],i)<make_pair(deg[j],j);});
  U best=~U(0); int aut=0;
  auto enumerate=[&](auto& self,int i)->void {
    if(i==n){
      U z=0;
      for(int j=1;j<n;j++)for(int k=0;k<j;k++)
        z=(z<<1)|((adj[order[j]]>>order[k])&1);
      if(z<best){best=z;aut=0;} if(z==best)aut++;
      return;
    }
    int j=i+1;
    while(j<n&&deg[order[i]]==deg[order[j]])j++;
    do{self(self,j);}while(next_permutation(order+i,order+j));
  };
  enumerate(enumerate,0);
  I fac=1;for(int j=2;j<=n;j++)fac*=j;assert(aut>0&&fac%aut==0);labelled+=fac/aut;
  bool ok=seen.emplace(n,best).second;assert(ok);
}
int main(){
 int prev=0,ngraphs=0,nneg=0;I tested=0,ct=0,positive=0;
 while(scanf("%d%d",&n,&m)==2){
  assert(3<=n&&n<=8&&m>=1&&m<=n*(n-1)/2);
  assert(!prev || prev==n);if(prev!=n){init();prev=n;}
  for(int i=0;i<m;i++){int x,y;int z=scanf("%d%d",&x,&y);assert(z==2&&x>=0&&x<n&&y>=0&&y<n&&x!=y);edges[i]=id[x][y];}
  check_graph();++ngraphs;done=0;
  for(auto &h:coefshared)for(auto &t:h)for(auto&r:t)for(auto&l:r)l[0]=l[1]=0;
  // Exchanging colours preserves the product. Fix the first edge red.
  visit(1,p[0].dest[edges[0]],0,1);
  assert(done==(I(1)<<(m-1)));tested+=done;
  for(int i=0;i<kinds;i++)if(freq[i]){add(full,i,freq[i]);freq[i]=0;}
  for(auto [r,s]:mixed){auto& x=mixcount[r*kinds+s];add(r,s,x);x=0;}
  mixed.clear();
  for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(v!=u)
  for(int w=0;w<n;w++)if(w!=u&&w!=v)for(int m=0;m<2;m++){
    ct++;bool neg=false;
    for(int k=0;k<=15;k++)neg|=coefshared[k][u][v][w][m]<0;
    if(!neg){positive++;continue;}
    I sh[16]={};
    for(int k=0;k<=15;k++){
      I bin=1;
      for(int l=0;l<=k;l++){sh[l]+=bin*coefshared[k][u][v][w][m];bin=bin*(k-l)/(l+1);}
    }
    if(*min_element(sh,sh+16)<0){
      if(nneg++<10)printf("BAD %d %d %d %d %d\n",ngraphs,u,v,w,m);
    }
  }
 }
 printf("graphs=%d colourings_up_to_swap=%lld coefficients=%lld raw_nonnegative=%lld shifted_failures=%d\n",ngraphs,(long long)tested,(long long)ct,(long long)positive,nneg);
 // Subtract graphs whose component containing vertex 0 has size i<k.
 I connected[9]={};assert(prev);
 for(int k=1;k<=prev;k++){
   connected[k]=I(1)<<(k*(k-1)/2);
   I binom=1;
   for(int i=1;i<k;i++){
      connected[k]-=binom*connected[i]*(I(1)<<((k-i)*(k-i-1)/2));
      binom=binom*(k-i)/i;
   }
 }
 assert(labelled==connected[prev]);
 printf("labelled representatives %lld / %lld complete\n",(long long)labelled,(long long)connected[prev]);
 assert(nneg==0);puts("nonnegative after x = 1+y");return 0;
}
