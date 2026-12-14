// Independent check. One integer per state; opposite rotation and a
// different seed, scale, and iteration count. Requires Clang or GCC.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <algorithm>
using u = __uint128_t;
using Vec = std::vector<u>;

static std::string number(u x) {
    std::string result;
    do {result.push_back(char('0'+x%10)); x/=10;} while (x);
    std::reverse(result.begin(),result.end());
    return result;
}
static void column(Vec& a, int m) {
    const unsigned n=a.size();
    // With m<=12 and input <2^100, all intermediates are bounded by
    // 5^12 * 2^100 < 2^128.
    for (unsigned gap=n/4;gap;gap/=4)
        for(unsigned base=0;base<n;base+=4*gap)
            for(unsigned i=base;i<base+gap;i++){
                u x=a[i],y=a[i+gap],z=a[i+2*gap],w=a[i+3*gap];
                a[i]=2*x+y+z+w;
                a[i+gap]=x+z;
                a[i+2*gap]=x+y;
                a[i+3*gap]=x;
            }
}
// Floor of 2^96 * a/b. Remainder < 2^100 before each shift.
static u quotient(u a,u b){
    u q=a/b;
    if(q>=(u(1)<<32))std::abort();
    for(int k=0;k<4;k++){
        a=(a%b)<<24;
        q=(q<<24)+a/b;
    }
    return q;
}
int main(){
    for(int m: {11,12}){
        unsigned n=1u<<(2*m);
        Vec v(n),a(n);
        for(unsigned i=0;i<n;++i)v[i]=u(1)<<(99-__builtin_popcount(i));
        for(int t=0;t<45;t++){
            a=v;
            column(a,m);
            u mx=a[0];
            int shift=0;
            while((mx>>shift)>=(u(1)<<100))++shift;
            u lo=~u(0),hi=0;
            for(unsigned i=0;i<n;i++){
                unsigned j=(i>>1)|((i&1)*(n/2));
                if(t<44) {
                    v[j]=a[i]>>shift;
                    if(!v[j] || v[j]>=(u(1)<<100))std::abort();
                } else {
                    u z=quotient(a[i],v[j]);
                    lo=std::min(lo,z);
                    hi=std::max(hi,z+1);
                }
            }
            if(t==44)std::cout << m << " " << number(lo) << " " << number(hi) << std::endl;
        }
    }
}
