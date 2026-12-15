// First enumerate the background, then extend over the six terminal edges.
#include <cstdint>
#include <cstdlib>
#ifdef NDEBUG
#error Enable C++ assertions for these checks
#endif
#include <array>
#include <algorithm>
#include <map>
#include <vector>
#include <iostream>
#include <cstdio>
#include <cassert>
#include <thread>
#include <atomic>
using namespace std;
using I=int64_t;
struct alignas(64) Part {uint16_t dest[30];uint8_t rank,links;};
static_assert(sizeof(Part)==64);
Part p[21147];
int endpoint[30][2];
void build(){
 int e=0;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)endpoint[e][0]=i,endpoint[e++][1]=j;
 for(int i=5;i<9;i++)for(int j=0;j<5;j++)endpoint[e][0]=i,endpoint[e++][1]=j;
 using A=array<int,9>;
 map<A,int> idx;
 vector<A> v;
 auto put=[&](A a){
   auto r=idx.emplace(a,(int)v.size());
   if(r.second)v.push_back(a);
   return r.first->second;
 };
 put({0,1,2,3,4,5,6,7,8});
 for(int i=0;i<(int)v.size();i++){
    auto u=v[i];auto& r=p[i];
    for(int j=0;j<9;j++)r.rank+=u[j]!=j;
    for(int j=0;j<3;j++){
       r.links|=(u[5]==u[6+j])<<j;
       r.links|=(u[6+(j+1)%3]==u[6+(j+2)%3])<<(j+3);
    }
    for(int k=0;k<30;k++){
       auto t=u;
       int a=u[endpoint[k][0]],b=u[endpoint[k][1]];
       if(a>b)swap(a,b);
       for(auto& c:t)if(c==b)c=a;
       r.dest[k]=put(t);
    }
 }
 assert(v.size()<=21147);
}
struct Graph{int code[5],edges[30],m;};
vector<Graph> gs;
atomic<int> ptr(0);
atomic<I> tests(0),upperBad(0),lowerBad(0),complete(0);
int lift[64][6],id4[64][64],nc=0;
struct State {int dest[6][2];int8_t cost[3][4];};
State states[120];
int slot(int x,int y,int k){
 if(((x&y)|((x&y)>>3))%8==7)return -1;
 assert(k>=0&&k<=16);
 return k*120+id4[x][y];
}
int cross(int x,int i){
 return (x==9 || x==18 || x==36) && !(x>>i&1);
}
void prepare(){
 int a[6]={0,0,0,2,3,1},b[6]={1,2,3,3,1,2};
 vector<int> all;
 for(int x=0;x<64;x++){
   array<int,4> c={0,1,2,3};
   auto add=[&](int i){
     int l=c[a[i]],r=c[b[i]];
     for(auto& e:c)if(e==l)e=r;
   };
   auto read=[&](){
     int r=0;for(int e=0;e<6;e++)r|=(c[a[e]]==c[b[e]])<<e;
     return r;
   };
   for(int e=0;e<6;e++)if(x>>e&1)add(e);
   if(x!=read())continue;
   all.push_back(x);
   for(int e=0;e<6;e++){
     auto save=c;add(e);lift[x][e]=read();c=save;
   }
 }
 assert(all.size()==15);
 for(int x:all)for(int y:all)if(x<=y)id4[x][y]=id4[y][x]=nc++;
 assert(nc==120);
 for(int x:all)for(int y:all)if(x<=y){
   auto& rec=states[id4[x][y]];
   for(int e=0;e<6;e++){
     int l=lift[x][e],r=lift[y][e];
     rec.dest[e][0]=slot(l,y,l!=x);
     rec.dest[e][1]=slot(x,r,r!=y);
   }
   for(int i=0;i<3;i++){
     auto v=rec.cost[i];
     int a1=x>>i&1,a2=y>>i&1,b1=x>>(i+3)&1,b2=y>>(i+3)&1;
     int j1=cross(x,i),j2=cross(y,i);
     v[0]=(a1-a2)*(b1-b2); v[1]=j1+j2;
     v[2]=a1*j2+a2*j1;v[3]=b1*j2+b2*j1;
   }
 }
}
struct Poly{
 I val[2040]={};
 int active[2040],sz=0;
 void put(int j,I w){
   if(j<0)return;
   assert(j<2040);
   if(!val[j])active[sz++]=j;
   val[j]+=w;
 }
 void clear(){
   for(int i=0;i<sz;i++)val[active[i]]=0;
   sz=0;
 }
};
struct Count{
 I total=0;
 Poly stack[7];
 Graph *g;
 int *edges;
 void go(int n,int a,int b,I w){
   auto &u=p[a],&v=p[b];
   int same=u.links&v.links;
   if(((same|(same>>3))&7)==7){total+=w<<n;return;}
   if(!n){
     total+=w;
     stack[0].put(slot(u.links,v.links,u.rank+v.rank),w);
     return;
   }
   int e=edges[--n],c=u.dest[e],d=v.dest[e];
   if(c==a&&d==b)go(n,a,b,w+w);
   else{go(n,c,b,w);go(n,a,d,w);}
 }
 void extend(int depth,int bits,int start){
   Poly& z=stack[depth];
   if(!z.sz)return;
   I rows[3][17][4]={};
   for(int i=0;i<z.sz;i++){
      int j=z.active[i];auto& r=states[j%120];
      for(int l=0;l<3;l++)for(int s=0;s<4;s++)rows[l][j/120][s]+=z.val[j]*r.cost[l][s];
   }
   for(int i=0;i<3;i++)for(int m=2;m<=3;m++){
      I f[18]={},h[18]={};bool fbad=false,hbad=false;
      for(int k=0;k<17;k++){
        auto v=rows[i][k];
        f[k]=v[0]-v[m];
        h[k]+=v[m]+v[0];
        h[k+1]=2*v[1]-v[0]-v[m];
        fbad|=f[k]<0;hbad|=h[k]<0;
      }
      hbad|=h[17]<0;
      for(int upper=0;upper<2;upper++){
        if(!(upper?hbad:fbad))continue;
        I *poly=upper?h:f;
        I sh[18]={};
        for(int k=0;k<18;k++){
          I bin=1;
          for(int l=0;l<=k;l++){sh[l]+=bin*poly[k];bin=bin*(k-l)/(l+1);}
        }
        if(*min_element(sh,sh+18)<0){
          auto idx=upper?++upperBad:++lowerBad;
          if(idx<16){
            char s1[4096];int t=snprintf(s1,sizeof s1,"BAD upper=%d %d %d %d %d %d added%d pair%d col%d:",upper,g->code[0],g->code[1],g->code[2],g->code[3],g->code[4],bits,i,m);
            for(int k=0;k<18;k++)t+=snprintf(s1+t,sizeof s1-t," %lld",(long long)poly[k]);
            puts(s1);fflush(stdout);
          }
        }
      }
   }
   for(int e=start;e<6;e++){
     auto &out=stack[depth+1];
     for(int i=0;i<z.sz;i++){
        int j=z.active[i];
        auto dest=states[j%120].dest[e];
        for(int k=0;k<2;k++)if(dest[k]>=0)out.put((j/120)*120+dest[k],z.val[j]);
     }
     extend(depth+1,bits|(1<<e),e+1);
     out.clear();
   }
 }
 void run(Graph &gr){
   g=&gr;edges=g->edges;
   int k=g->m;
   if(k)go(k-1,p[0].dest[edges[k-1]],0,1);
   else go(0,0,0,1);
   assert(total==(I(1)<<max(0,k-1)));tests+=total;
   extend(0,0,0);
 }
};
void worker(){
 while(1){
  int i=ptr++;if(i>=(int)gs.size())return;
  Count c;c.run(gs[i]);
  if(++complete%10000==0)fprintf(stderr,"%lld graphs, %lld pairs, %lld upper, %lld lower\n",(long long)complete.load(),(long long)tests.load(),(long long)upperBad.load(),(long long)lowerBad.load());
 }
}
int main(int argc,char**argv){
 build();prepare();
 int th=argc>1?atoi(argv[1]):5;
 assert(th>=1);Graph g{};
 while(cin>>g.code[0]>>g.code[1]>>g.code[2]>>g.code[3]>>g.code[4]){
  assert(g.code[0]>=0&&g.code[0]<1024);for(int i=1;i<=4;i++)assert(g.code[i]>=0&&g.code[i]<32);
  int h=g.code[0];for(int j=1;j<=4;j++)h|=g.code[j]<<(5*j+5);
  g.m=0;
  for(int j=0;j<30;j++)if(h>>j&1)g.edges[g.m++]=j;
  gs.push_back(g);
 }
 sort(gs.begin(),gs.end(),[](auto& a,auto& b){return a.m>b.m;});
 vector<thread> pool;
 for(int i=0;i<th;i++)pool.emplace_back(worker);
 for(auto &w:pool)w.join();

 assert(complete==508140 && tests==67087049781LL && !upperBad && !lowerBad);
 printf("graphs %lld colours %lld upper %lld lower %lld\n",(long long)complete.load(),(long long)tests.load(),(long long)upperBad.load(),(long long)lowerBad.load());
}
