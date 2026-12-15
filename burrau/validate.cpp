// Fixed-point Taylor integration. All decisions about validity use integers.
#include <gmpxx.h>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <algorithm>
#include <vector>
#include <stdexcept>
using namespace std;
using Z=mpz_class;
const int mass[]={3,4,5}, B=40, MAXN=1500;
const long BASE=1L<<B;
int P;
Z H;
struct Poly{ Z a[MAXN+2]; Z& operator[](int i){return a[i];}};
Poly q[3][2],D[3][2],z[3],g[3];
Z vel[3][2],E,F;
long tick;
void require(bool ok,const char* msg){if(!ok)throw runtime_error(msg);}
Z ceildiv(const Z& a,const Z& b){Z v;mpz_cdiv_q(v.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return v;}
Z root(const Z& a){Z r;mpz_sqrt(r.get_mpz_t(),a.get_mpz_t());return r;}
unsigned bits(const Z& x){return mpz_sizeinbase(x.get_mpz_t(),2);}
void addmul(Z& a,const Z& x,const Z& y){mpz_addmul(a.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());}
void product(Z& a, Poly& x,Poly& y,int n){
 for(int i=0;i<=n;++i)addmul(a,x[i],y[n-i]);
}
Z tail(Poly& x,int m,Poly& y,int n,int from){
 Z s=0,sum=0;
 int j=n;
 for(int i=0;i<=m;++i){
  while(j>=0 && i+j>=from){s+=abs(y[j]);--j;}
  if(x[i]>=0)addmul(sum,x[i],s);else mpz_submul(sum.get_mpz_t(),x[i].get_mpz_t(),s.get_mpz_t());
 }
 return ceildiv(sum,H);
}
double approx(const Z& a){
 long ex;double d=mpz_get_d_2exp(&ex,a.get_mpz_t());return ldexp(d,ex-P);
}
void trim(){
 int s=int(min(bits(E),bits(F)))-200;
 if(s<32)return;
 s=32*(s/32);P-=s;
 require(P>210,"too little precision");H=Z(1)<<P;
 E=(E>>s)+4;F=(F>>s)+4;
 for(int j=0;j<3;j++)for(int l=0;l<2;l++){
  q[j][l][0]>>=s;vel[j][l]>>=s;
 }
}
int step(double fraction){
 trim();
 double minr=1e6;
 for(int j=0;j<3;j++){
  int k=(j+1)%3;
  minr=min(minr,hypot(approx(q[j][0][0]-q[k][0][0]),approx(q[j][1][0]-q[k][1][0])));
 }
 long h=long(BASE*fraction*sqrt(minr*minr*minr/12));
 require(h>0 && h<BASE,"step size");
 Z hh=Z(h)*h;
 for(int j=0;j<3;j++)for(int l=0;l<2;l++)q[j][l][1]=(vel[j][l]*h)>>B;
 int quiet=0,N=0;
 for(int n=0;n<MAXN;n++){
  unsigned peak=0;
  for(int j=0;j<3;j++)for(int l=0;l<2;l++)q[j][l][n+2]=0;
  for(int j=0;j<3;j++){
   int k=(j+1)%3;
   Z r=0;
   for(int l=0;l<2;l++){
    auto& x=D[j][l];
    x[n]=q[k][l][n]-q[j][l][n];
    for(int i=0;i<n-i;i++){addmul(r,x[i],x[n-i]);addmul(r,x[i],x[n-i]);}
    if(n%2==0)addmul(r,x[n/2],x[n/2]);
   }
   z[j][n]=r>>P;
   if(!n){
    Z u=z[j][0];require(u>0,"zero distance");
    g[j][0]=root((Z(1)<<(5*P))/(u*u*u));
   }else{
    Z a=0,tmp;
    for(int i=1;i<=n;i++){tmp=z[j][i]*(2*n+i);addmul(a,tmp,g[j][n-i]);}
    g[j][n]=(-a)/(2*n*z[j][0]);
   }
   peak=max(peak,bits(g[j][n]));
   peak=max(peak,bits(z[j][n]));
   for(int l=0;l<2;l++){
    Z f=0;product(f,D[j][l],g[j],n);
    f=((f*hh)>>(P+2*B))/((n+1)*(n+2));
    q[j][l][n+2]+=mass[k]*f;q[k][l][n+2]-=mass[j]*f;
    peak=max(peak,bits(D[j][l][n]));
   }
  }
  quiet=peak<=25 ?quiet+1:0;
  if(quiet==5){N=n+1;break;}
 }
 require(N>=6,"order limit");
 Z delta=1,Lmin=128*H;
 for(int j=0;j<3;j++){
  int k=(j+1)%3;
  Z mag=0,dist2=0;
  for(int l=0;l<2;l++){
   auto& x=D[j][l];
   for(int n=N;n<=N+1;n++)x[n]=q[k][l][n]-q[j][l][n];
   Z rad=0;for(int n=1;n<=N+1;n++)rad+=abs(x[n]);
   Z gap=abs(x[0])-rad;if(gap>0)dist2+=gap*gap;
   mag+=abs(x[0])+rad;
   delta+=tail(x,N+1,x,N+1,N)+tail(x,N+1,g[j],N-1,N);
  }
  delta+=tail(z[j],N-1,g[j],N-1,N);
  require(mag<120*H,"distance upper bound");
  Z r=root(dist2);
  if(r<Lmin)Lmin=r;
 }
 require(Lmin*16384>H,"lower separation");
 Z err=delta*(N+2)*(N+2)<<105;
 require((err<<35)<H,"defect too large");
 // r=Lmin/H lower bounds reference distances. In the tube use 99 percent of r.
 Z num=hh*36*1000000*H*H*H;
 Z den=(Lmin*Lmin*Lmin*970299)<<(2*B);
 require(num<den,"Lipschitz step too large");
 Z nextE=ceildiv((E+ceildiv(h*F,BASE)+err)*2*den,2*den-num);
 require(nextE*200<Lmin,"tube too large");
 F+=ceildiv((err+ceildiv(nextE*num,den))*BASE,h)+2;
 E=nextE;
 for(int j=0;j<3;j++)for(int l=0;l<2;l++){
  Z u=0;
  for(int n=1;n<=N+1;n++){
   q[j][l][0]+=q[j][l][n];u+=q[j][l][n]*n;
  }
  vel[j][l]=(u<<B)/h;
 }
 tick+=h;
 return N;
}
void finish(){
 require(tick>=62*BASE,"time short");
 for(int i=0;i<3;i++){
  for(int l=0;l<2;l++)gmp_printf("body %d axis %d q=%Zd v=%Zd\n",i+1,l,q[i][l][0].get_mpz_t(),vel[i][l].get_mpz_t());
 }
 gmp_printf("tick=%ld P=%d E=%Zd F=%Zd\n",tick,P,E.get_mpz_t(),F.get_mpz_t());
 Z A=0,W=0,S=0,dot=0,jac=0;
 for(int l=0;l<2;l++){
  Z u=9*q[0][l][0]-4*q[1][l][0]-5*q[2][l][0];
  Z v=9*vel[0][l]-4*vel[1][l]-5*vel[2][l];
  Z r=q[2][l][0]-q[1][l][0], w=vel[2][l]-vel[1][l];
  Z y=vel[2][1-l]-vel[1][1-l];
  Z lo=abs(u)-18*E;
  if(lo>0)A+=lo*lo;
  W+=(abs(u)+18*E)*(abs(u)+18*E);
  S+=(abs(r)+2*E)*(abs(r)+2*E);
  dot+=u*v-18*E*abs(v)-18*F*abs(u)-324*E*F;
  jac+=(1-2*l)*r*y+2*E*abs(y)+2*F*abs(r)+4*E*F;
 }
 require(A>72*72*H*H && S<4*H*H,"distances");
 require(dot>0 && 25*dot*dot>13*13*81*H*H*W,"radial velocity");
 require(10*jac < -3*H*H,"binary angular momentum");
 puts("PASS: outer distance > 8, radial speed > 13/5, binary distance < 2, signed angular momentum per reduced mass < -3/10");
 puts("{\"interval\":[\"1\",\"1\"]}");
}
int main(){
 P=1472;H=Z(1)<<P;E=F=Z(1)<<200;
 int a[3][2]={{1,3},{-2,-1},{1,-1}};
 for(int j=0;j<3;j++)for(int l=0;l<2;l++)q[j][l][0]=H*a[j][l];
 int next=0;
 for(int i=1;tick<62*BASE;i++){
  int n=step(0.13);
  if(i==1 || tick>=next*BASE || i%100==0){
   printf("step %d t=%.8f bits=%d n=%d e=%.2g f=%.2g cpu=%.1f\n",i,tick/double(BASE),P,n,approx(E),approx(F),clock()/double(CLOCKS_PER_SEC));fflush(stdout);
   if(tick>=next*BASE)next++;
  }
 }
 finish();
}
