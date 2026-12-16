// Exhaustive, deterministic finite diagnostics over F_3[T].
// Coefficients in radix 3, T^j digit has place 3^j. Requires C++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using ll=long long;
using ld=long double;
int Q[20];
struct Pl {unsigned ones,twos;};
vector<Pl> bits;
unsigned repr[512];
int encode(Pl x){
  auto value=[](unsigned b){return repr[b&511]+repr[b>>9]*19683;};
  return int(value(x.ones)+2*value(x.twos));
}
Pl plus3(Pl x,Pl y){
  unsigned a=~(x.ones|x.twos),b=~(y.ones|y.twos);
  return {(a&y.ones)|(x.ones&b)|(x.twos&y.twos),(a&y.twos)|(x.twos&b)|(x.ones&y.ones)};
}
int mul(int a,int b){
  Pl x=bits[a],acc{0,0};
  while(b){
    if(b%3==1)acc=plus3(acc,x);
    if(b%3==2)acc=plus3(acc,{x.twos,x.ones});
    b/=3;x.ones<<=1;x.twos<<=1;
  }
  return encode(acc);
}
int minusone(int x){return x%3 ? x-1 : x+2;}
struct Fact {int p,j,v;};
int degp(int x){int k=0;while(x>=3){x/=3;++k;}return k;}
vector<int> sp,quo,mu;
vector<Fact> factorize(int x){
  vector<Fact> z;
  while(x>1){
    int p=sp[x],v=0;
    do{++v;x=quo[x];}while(x>1 && sp[x]==p);
    z.push_back({p,degp(p),v});
  }
  return z;
}
vector<int> divs(const vector<Fact>& f){
  vector<int> z{1};
  for(auto t:f){
    int size=z.size();
    for(int e=0;e<t.v;e++)for(int i=0;i<size;i++)z.push_back(mul(z[e*size+i],t.p));
  }
  return z;
}
// Truncated -mu_low*mu_low*1, retaining ordered pairs and repeated factors.
int model(const vector<Fact>& f,int U){
  int m[11][11]={{1}};
  for(auto t:f)for(int i=U;i>=0;i--)for(int j=U;j>=0;j--){
    int s=m[i][j];
    if(i+t.j<=U)m[i+t.j][j]-=s;
    if(j+t.j<=U)m[i][j+t.j]-=s;
    if(t.v>=2 && i+t.j<=U && j+t.j<=U)m[i+t.j][j+t.j]+=s;
  }
  int sum=0;
  for(int i=0;i<=U;i++)for(int j=0;j<=U;j++)sum-=m[i][j];
  return sum;
}
void tables(int h){
  int limit=2*Q[h];
  bits.resize(limit);
  for(unsigned i=1;i<512;i++)repr[i]=3*repr[i/2]+i%2;
  for(int i=1;i<limit;i++){
    auto x=bits[i/3];
    bits[i]={2*x.ones+unsigned(i%3==1),2*x.twos+unsigned(i%3==2)};
    assert(encode(bits[i])==i);
  }
  sp.resize(limit);quo.resize(limit);mu.resize(limit);
  mu[1]=1;
  for(int d=1;d<=h;d++){
    for(int x=Q[d];x<2*Q[d];x++){
      if(!sp[x]){
        sp[x]=x;quo[x]=1;
        for(int j=1;j<=h-d;j++)for(int b=Q[j];b<2*Q[j];b++){
          int y=mul(x,b);
          if(!sp[y]){sp[y]=x;quo[y]=b;}
        }
      }
      mu[x]=sp[quo[x]]==sp[x]?0:-mu[quo[x]];
    }
  }
}
struct Row {ll sig,model,tail,prime;};
void run(int n,int r,int s,int U){
  const int u=n-s,a=n-r;
  assert(n<=15 && r<=11 && s<=11 && a<=s && r>u && s>=r && U<=10 && 2*U<r);
  int N=Q[n],qr=Q[r],qs=Q[s],qu=Q[u],qa=Q[a],kmax=min(r,u+1);
  vector<int> head(N,-1),nxt(N);
  vector<vector<int>> ds(qr);
  vector<int> mod(qr),pr(qr),sem(qr);
  for(int h=0;h<qr;h++){
    auto f=factorize(qr+h);
    ds[h]=divs(f);
    mod[h]=model(f,U);
    pr[h]=f.size()==1 && f[0].v==1;
    sem[h]=f.size()==2 && f[0].v==1 && f[1].v==1 && min(f[0].j,f[1].j)>U;
    if(pr[h])assert(mu[qr+h]==-1 && mod[h]==-1);
    if(sem[h])assert(mu[qr+h]==1 && mod[h]==-1);
    for(int A=0;A<qa;A++){
      int x=mul(qr+h,qa+A)-N,j=h*qa+A;
      assert(0<=x && x<N);nxt[j]=head[x];head[x]=j;
    }
  }
  // Each P sees at most one hit for each marked H since u<r.
  vector<int> cnt(2*qr),used;
  vector<Row> row(2*qr);
  vector<ld> sumsq(kmax+1),sum1(kmax+1);
  ld ambiguity=0;
  ll ntot=0,npr=0,nsem=0,nmix=0,n2=0,m2=0,z2=0,p2=0;
  ll co_mu=0,co_tail=0,co_mp=0,co_pp=0;
  for(int P=qs;P<2*qs;P++){
    int units[20]={};
    for(int d:divs(factorize(P))){
      int j=degp(d);
      for(int k=j;k<=max(a,kmax);k++)units[k]+=mu[d]*Q[k-j];
    }
    ll pp=0,ss=0;
    for(int B=qu;B<2*qu;B++){
      int x=minusone(mul(P,B))-N;
      for(int i=head[x];i!=-1;i=nxt[i]){
        int h=i/qa;
        ntot++;pp+=pr[h];ss+=sem[h];
        for(int d:ds[h]){
          if(cnt[d]++==0)used.push_back(d);
          row[d].sig+=mu[qr+h];row[d].model+=mod[h];row[d].prime+=pr[h];
        }
      }
    }
    row[1].tail=row[1].sig-row[1].model;
    n2+=row[1].sig*row[1].sig;m2+=row[1].model*row[1].model;
    z2+=row[1].tail*row[1].tail;p2+=pp*pp;
    npr+=pp;nsem+=ss;nmix+=(ss>0 && pp>0);
    if(pp+ss)ambiguity+=4.L*pp*ss/(pp+ss);
    // D having no hits account for units[k] * target before the correction below.
    ld per[20]={},target[20]={};
    for(int k=0;k<=kmax;k++){
      target[k]=(ld)units[a]/qa/Q[k];per[k]=units[k]*target[k];
    }
    for(int d:used){
      Row w=row[d];w.tail=w.sig-w.model;
      co_mu+=mu[d]*w.sig*w.sig;co_tail+=mu[d]*w.tail*w.tail;
      co_mp+=mu[d]*w.model*w.prime;co_pp+=mu[d]*w.prime*w.prime;
      int k=degp(d);
      if(k<=kmax)per[k]+=fabs((ld)cnt[d]/qu-target[k])-target[k];
      row[d]={};cnt[d]=0;
    }
    used.clear();
    for(int k=0;k<=kmax;k++){sum1[k]+=per[k];sumsq[k]+=per[k]*per[k];}
  }
  ll pi=0;for(int x:pr)pi+=x;
  assert(npr*qr==pi*N);
  assert(co_pp==p2-npr);
  cout<<"n r s u U "<<n<<" "<<r<<" "<<s<<" "<<u<<" "<<U<<'\n';
  cout<<"all prime semipr mixedP "<<ntot<<" "<<npr<<" "<<nsem<<" "<<nmix<<'\n';
  cout<<"denominator "<<ll(qs)*qu*qu<<" mu2 M2 R2 prime2 "<<n2<<" "<<m2<<" "<<z2<<" "<<p2<<'\n';
  cout<<"coprime mu_mu R_R M_prime prime_prime "<<co_mu<<" "<<co_tail<<" "<<co_mp<<" "<<co_pp<<'\n';
  cout<<"ambiguity "<<ambiguity/N<<" lower_vs_two_classes "<<(npr+nsem?ambiguity/(npr+nsem):0)<<'\n';
  for(int k=0;k<=kmax;k++){
    cout<<" k "<<k<<" mean_abs "<<sum1[k]/qs<<" rms_abs "<<sqrt(sumsq[k]/qs)
        <<" range "<<(k>u?"above-u":(k==u?"at-u":(2*k<2*r-n?"inside":"intervening")))<<'\n';
  }
  cout<<flush;
}
int main(){
  Q[0]=1;for(int k=1;k<20;k++)Q[k]=3*Q[k-1];
  tables(11);cout<<fixed<<setprecision(10);
  for(auto a:vector<array<int,4>>{{6,4,4,1},{7,5,5,1},{9,6,7,1},{10,7,7,1},
       {11,7,8,1},{12,8,9,1},{13,9,9,2},{14,9,10,2},{15,10,11,2}})
    run(a[0],a[1],a[2],a[3]);
}
