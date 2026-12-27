// Independent shortest paths over all states. A state is the set on the
// left bank and the bank containing the torch. Both directions permit
// any nonempty group up to the capacity.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <queue>
#include <utility>
#include <vector>
using namespace std;
using Time = long long;
using Row = vector<Time>;
Time optimum(const Row& f, int n, int c) {
    int all=(1<<n)-1;
    vector<Time> dist(2*(1<<n),INT64_MAX);
    using Node=pair<Time,int>;
    priority_queue<Node,vector<Node>,greater<Node>> todo;
    dist[all*2]=0;
    todo.emplace(0,all*2);
    while(!todo.empty()) {
        auto [t,v]=todo.top();
        todo.pop();
        if (t!=dist[v]) continue;
        if (v==1) return t;
        int s=v>>1, bank=v&1;
        int eligible=bank ? (s^all) : s;
        for(int a=eligible;a;a=(a-1)&eligible) {
            if(__builtin_popcount(a)>c) continue;
            int u=2*(s^a)+(1-bank);
            Time z=t+f[32-__builtin_clz(a)];
            if(z<dist[u]) {
                dist[u]=z;
                todo.emplace(z,u);
            }
        }
    }
    throw logic_error("unreachable");
}
int main(){
    constexpr int N=13;
    int count=0, exact=0, blocks=0, tight=0, sharp=0;
    for(int mode=0;mode<7;mode++) {
        Row f(N+1);
        for(int i=1;i<=N;i++) {
            if(mode==0) f[i]=i;
            if(mode==1) f[i]=i*i;
            if(mode==2) f[i]=1LL<<i;
            if(mode==3) f[i]=100+i;
            if(mode==4) f[i]=f[i-1]+(i%3==0 ? 7 : 1);
            if(mode==5) f[i]=i*i*i;
            if(mode==6) f[i]=i==1?3:3*f[i-1];
        }
        for(int c=2;c<=8;c++) {
            Row T(N+1),W(c+1);
            for(int k=2;k<=c;k++) {
                W[k]=f[k];
                for(int i=1;i<=k;i++) W[k]+=f[i];
            }
            for(int n=1;n<=N;n++) {
                T[n]=optimum(f,n,c);
                count++;
                if(n<=c) assert(T[n]==f[n]);
                if(mode==1 || mode==2 || mode==5 || mode==6) {
                    int r=n-c;
                    int cut=min(c,mode==1?4:mode==2?3:2);
                    Time val=f[n];
                    if(r>0 && r<cut) val+=f[1]+f[r+1];
                    if(r>=cut) {
                        val+=T[r]+f[1]+2*f[2];
                        if(mode==2 && c>=3 && r==c+1) val-=2;
                    }
                    assert(T[n]==val);
                    sharp++;
                }
                if(mode==0 && n>c && n<=5*c-4) {
                    int k=(n-2)/(c-1)+1;
                    const int d[]={0,0,2,5,8,12};
                    assert(T[n]==k*n-k*(k-1)*c/2+d[k]);
                    exact++;
                }
                for(int k=2;k<=c;k++) {
                    int a=n-c*(k-1);
                    if(a<k) continue;
                    bool best=true;
                    for(int j=2;j<=c;j++) if(W[k]*(j-1)>W[j]*(k-1)) best=false;
                    if(!best) continue;
                    Time est=T[a]+W[k];
                    for(int j=1;j<=k-1;j++) est+=f[a+j*c];
                    assert(T[n]<=est);
                    blocks++;
                    tight+=T[n]==est;
                }
            }
            cout << "family " << mode << ", c=" << c << "   ";
            for(int n=1;n<=N;n++) cout<<T[n]<<" ";
            cout<<"\n";
        }
    }
    cout<<"Optima computed: "<<count<<"\nExact small-range checks: "<<exact
        <<"\nAll-n power/exponential checks: "<<sharp<<"\nBlock upper bounds checked: "<<blocks
        <<"\nOf those, equalities: "<<tight<<"\n";
}
