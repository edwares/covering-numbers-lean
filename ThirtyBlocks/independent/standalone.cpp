// Standalone search for the balanced octet lemma.  No input files.
// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv standalone.cpp -o standalone
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>

using namespace std;
using I = int64_t;
using V = vector<int>;
using U = uint64_t;
using P = array<int,7>;
#define ck(x) do{if(!(x)){cerr<<"FAIL line "<<__LINE__<<endl;abort();}}while(false)
int size_of(int x){return __builtin_popcount((unsigned)x);}
const int H=127, ALL=16383;
V triples;
vector<P> perms;
int perm(int a,const P& p){
    int t=0;for(int i=0;i<7;i++)if(a>>i&1)t|=1<<p[i];
    return t;
}

// Precompute equation vectors. The last coordinate is redundant in the two-half system.
int A[16384][13];
void setup(){
    P p={0,1,2,3,4,5,6};
    do perms.push_back(p);while(next_permutation(p.begin(),p.end()));
    for(int t=0;t<=H;t++)if(size_of(t)==3)triples.push_back(t);
    for(int x=0;x<=ALL;x++){
        A[x][0]=11*(x&1)-5;
        for(int j=1;j<13;j++)A[x][j]=((x>>j)&1)-(x&1);
    }
}

// Require positive coefficients for all elements in must and nonnegative for may.
// Return true ONLY after directly checking an integer separating functional.
// Otherwise give a collection of optional indices on which it is worth branching.
I calls=0,pivots=0,maxweight=0;
template<int m> bool separated(const V& must,const V& may,V& suggest){
    calls++;
    constexpr int rhs=m;
    I b[m+1][m+1]={}; // inverse basis (with row signs), objective, and RHS
    for(int i=0;i<m;i++){
        I sum=0;
        for(int x:must)sum+=A[x][i];
        b[i][i]=(sum>0?-1:1);
        b[i][rhs]=abs(sum);
        b[m][i]=-b[i][i];
        b[m][rhs]-=abs(sum);
    }
    int n=int(must.size()+may.size());
    int basis[m];
    iota(basis,basis+m,n);
    I denom=1;
    auto mask=[&](int j){return j<int(must.size())?must[j]:may[j-must.size()];};
    auto dot=[&](int i,int x){
        I z=0;
        for(int j=0;j<m;j++)z+=b[i][j]*A[x][j];
        return z;
    };
    for(int iteration=0;;iteration++){
        ck(iteration<20000);
        if(b[m][rhs]==0){
            for(int i=0;i<m;i++)
                if(b[i][rhs]>0 && basis[i]>=int(must.size()) && basis[i]<n)
                    suggest.push_back(mask(basis[i]));
            return false;
        }
        int enter=-1; I best=0;
        for(int j=0;j<n;j++){
            I price=dot(m,mask(j));
            if(price<best){enter=j;best=price;if(iteration>=80)break;}
        }
        if(enter<0){
            // Only this check is used to justify pruning a branch.
            bool strict=false;
            for(int i=0;i<m;i++){maxweight=max(maxweight,abs(b[m][i]));ck(abs(b[m][i])<=1000000000);}
            for(int x:must){I y=dot(m,x);ck(y>=0);strict|=(y>0);}
            for(int x:may)ck(dot(m,x)>=0);
            ck(strict);return true;
        }
        int leave=-1;I col[m+1];
        for(int i=0;i<m;i++){
            col[i]=dot(i,mask(enter));
            if(col[i]<=0)continue;
            if(leave<0){leave=i;continue;}
            __int128 l=__int128(b[i][rhs])*col[leave], r=__int128(b[leave][rhs])*col[i];
            if(l<r || (l==r && basis[i]<basis[leave]))leave=i;
        }
        ck(leave>=0);
        col[m]=best;
        I d=col[leave];
        for(int i=0;i<=m;i++)if(i!=leave)for(int j=0;j<=m;j++){
            __int128 z=__int128(d)*b[i][j]-__int128(col[i])*b[leave][j];
            __int128 u=z/denom;
            ck(-1000000000000LL<u && u<1000000000000LL && u*denom==z);
            b[i][j]=I(u);
        }
        basis[leave]=enter;
        denom=d;pivots++;
    }
}

// Test all multiplicity choices on each orbit of triple systems. Once the
// small triples are chosen (with repetition), degrees determine what the
// one, two or three large traces must supply.
I uniform_count=0;
int minD=100,maxC=0;
void large(const V& types,const V& small,P need,V& big,int n,int atLeast){
    if(n==0){
        ck(all_of(need.begin(),need.end(),[](int v){return v==0;}));
        int D=0,C=0;
        for(int x:small){
            D+=int(count(small.begin(),small.end(),x))-1;
            for(int y:big)if((x&y)==x)C++;
        }
        D/=2;
        minD=min(minD,D);maxC=max(maxC,C);
        ck(D>=3 && C<=3);
        uniform_count++;
        return;
    }
    int required=0,forbidden=0;
    for(int i=0;i<7;i++){
        if(need[i]>n || need[i]<0)return;
        if(need[i]==n)required|=1<<i;
        if(!need[i])forbidden|=1<<i;
    }
    // With n=1 all remaining degrees are fixed. Earlier large traces are
    // taken in nondecreasing order of their masks.
    for(int x=n==1?required:atLeast;x<= (n==1?required:126);x++){
        if(x<atLeast || size_of(x)<4 || size_of(x)>6)continue;
        if((x&required)!=required || (x&forbidden))continue;
        if(any_of(types.begin(),types.end(),[x](int t){return !(t&x);}))continue;
        P z=need;for(int i=0;i<7;i++)z[i]-=x>>i&1;
        big.push_back(x);large(types,small,z,big,n-1,x);big.pop_back();
    }
}
void mult(const V& types,int index,V& small,P need){
    if(index==int(types.size())){
        int n=13-int(small.size());
        if(1<=n && n<=3){
            V big;large(types,small,need,big,n,1);
        }
        return;
    }
    int t=types[index];size_t old=small.size();
    while(int(small.size()+types.size())-index<=12){
        small.push_back(t);
        for(int i=0;i<7;i++)need[i]-=t>>i&1;
        if(*min_element(need.begin(),need.end())<0)break;
        mult(types,index+1,small,need);
    }
    small.resize(old);
}

// Labelled intersecting systems of triples, reduced only by explicitly marking
// every image of each newly encountered system under the 7! permutations.
unordered_set<U> covered;
int numbered[128],kinds=0;
V F,F6;
int missing;
vector<array<U,35>> imgs;
V initial6,initial7;
void stage1(U mask,int start,V& used){
    if(!covered.count(mask)){
        kinds++; V small;mult(used,0,small,{6,6,6,6,6,6,6});
        for(auto& tr:imgs){
            U y=0;
            for(int t:used)y|=tr[numbered[t]];
            covered.insert(y);
        }
        V more={H};
        for(int a=1;a<H;a++)if(size_of(a)>=4 &&
            all_of(used.begin(),used.end(),[a](int t){return (a&t)!=0;}))more.push_back(a);
        V unused;
        if(!used.empty() && !separated<7>(used,more,unused)){
            ck(used.size()==6 || used.size()==7);
            for(int i:used)for(int j:used)if(i!=j)ck(size_of(i&j)==1);
            if(used.size()==6){
                ck(F6.empty());F6=used;
                missing=0;
                for(int i=0;i<7;i++){
                    int q=0;for(int t:used)q+=t>>i&1;
                    if(q==2)missing|=1<<i;else ck(q==3);
                }
                ck(size_of(missing)==3);
                for(int t:used)ck(size_of(t&missing)==1);
                for(int x:more)if(x!=H){
                    V req=used;req.push_back(x);V hints;
                    if(!separated<7>(req,more,hints))initial6.push_back(x);
                }
            }else{
                ck(F.empty());F=used;
                initial7=more;
                initial7.erase(initial7.begin()); // remove slack column
            }
        }
    }
    for(int i=start;i<35;i++){
        int t=triples[i];
        if(any_of(used.begin(),used.end(),[t](int u){return !(u&t);}))continue;
        used.push_back(t);
        stage1(mask|(U(1)<<i),i+1,used);
        used.pop_back();
    }
}
void first(){
    for(int i=0;i<35;i++)numbered[triples[i]]=i;
    for(auto p:perms){
        array<U,35> tr;
        for(int i=0;i<35;i++)tr[i]=U(1)<<numbered[perm(triples[i],p)];
        imgs.push_back(tr);
    }
    V used;stage1(0,0,used);
    ck(!F.empty() && !F6.empty());
    cout<<"First half: "<<covered.size()<<" labelled families, "<<kinds<<" orbits. Larger traces "
        <<initial6.size()<<" and "<<initial7.size()<<endl;
    cout<<"Uniform trace multisets tested (modulo triple-system symmetry): "<<uniform_count
        <<", min D = "<<minD<<", max C = "<<maxC<<endl;
    covered.clear();
}

// Second half. Encode an actual support as its first-half trace t (low bits)
// together with the OMITTED second-half set d (high bits).  ALL is the anchor.
int decode(int v){return v^(H<<7);}
bool meets(int x,const V& fixed){
    int a=decode(x);
    for(size_t i=0;i<fixed.size();i++){
        if(x==fixed[i])return false;
        int pair=a&decode(fixed[i]);
        if(size_of(pair)<3)return false;
        for(size_t j=0;j<i;j++)if(!(pair&decode(fixed[j])))return false;
    }
    return true;
}
I splits,exclusions,octets,options,allseeds;
bool direct(const V& fixed){
    // Anchor plus representatives of the seven different lines with size-3 meetings.
    if(fixed.size()<8)return false;
    V selected={ALL};
    auto take=[&](auto&& self,int i)->bool{
        if(selected.size()==8)return true;
        for(;i<int(fixed.size());i++){
            int x=fixed[i];
            if(any_of(selected.begin(),selected.end(),[&](int y){return size_of(decode(x)&decode(y))!=3;}))continue;
            selected.push_back(x);
            if(self(self,i+1))return true;
            selected.pop_back();
        }
        return false;
    };
    return take(take,0);
}
void branch(V& fixed,const V& pool){
    if(direct(fixed)){octets++;return;}
    if(fixed.size()==14 && !pool.empty()){V empty;branch(fixed,empty);return;} // slack is separate; at 14 no more supports possible
    V may=pool;may.push_back(ALL);
    V must(fixed.begin()+1,fixed.end()),suggest;
    if(separated<13>(must,may,suggest)){exclusions++;return;}
    int use=-1,loss=-1;
    for(int x:suggest)if(x!=ALL){
        int score=0;
        fixed.push_back(x);
        for(int y:pool)if(!meets(y,fixed))score++;
        if(direct(fixed))score+=int(pool.size());
        fixed.pop_back();
        if(score>loss){use=x;loss=score;}
    }
    ck(use!=-1);
    ++splits;
    V yes,no;
    fixed.push_back(use);
    for(int y:pool)if(y!=use){
        no.push_back(y);
        if(meets(y,fixed))yes.push_back(y);
    }
    branch(fixed,yes);
    fixed.pop_back();
    branch(fixed,no);
}

V lines,eligible;
vector<array<int,128>> line_actions;
unordered_set<U> visited;
U signature(P s){
    sort(s.begin(),s.end());
    U key=0;for(int a:s)key=128*key+a;
    return key;
}
void grow(int i,P signatures,V& fixed){
    if(i==int(lines.size())){
        allseeds++;
        if(visited.count(signature(signatures)))return;
        for(auto& f:line_actions){
            P q=signatures;for(int& x:q)x=f[x];
            visited.insert(signature(q));
        }
        V pool;
        
        // Choose representatives minimizing the sum of pairwise intersections
        // of their omitted triples. Discard a switch only if it REDUCES that
        // integer. Equal scores stay. No lexicographic tie-breaking is used.
        for(int x:eligible)if(meets(x,fixed)){
            auto it=find(lines.begin(),lines.end(),x&H);
            if(it!=lines.end()){
                int z=fixed[1+(it-lines.begin())];
                int gain=0;
                for(int u:fixed)if(u!=z)
                    gain+=size_of((u&x)>>7)-size_of((u&z)>>7);
                if(gain<0)continue;
            }
            pool.push_back(x);
        }
        options+=pool.size();
        branch(fixed,pool);
        return;
    }
    for(int d:triples){
        // Among identical columns of the partial incidence matrix, selecting a
        // prefix suffices. Sorting the full columns realizes this for every prefix.
        bool ok=true;P s=signatures;
        for(int j=0;j<7;j++)if(d>>j&1){
            if(j && signatures[j-1]==signatures[j] && !(d>>(j-1)&1)){ok=false;break;}
            s[j]|=1<<i;
        }
        if(!ok)continue;
        int x=lines[i]|(d<<7);
        if(!meets(x,fixed))continue;
        fixed.push_back(x);grow(i+1,s,fixed);fixed.pop_back();
    }
}
void second(bool six){
    lines=six?F6:F;
    V allowed=six?initial6:initial7;
    int n=int(lines.size());
    for(int t:lines)allowed.push_back(t);
    eligible.clear();visited.clear();line_actions.clear();
    for(int t:allowed)for(int d=0;d<=H;d++)if(size_of(t)==size_of(d))eligible.push_back(t|(d<<7));
    for(P p:perms){
        P move={};bool ok=true;
        for(int i=0;i<n;i++){
            int a=perm(lines[i],p);
            auto it=find(lines.begin(),lines.end(),a);
            if(it==lines.end()){ok=false;break;}
            move[i]=int(it-lines.begin());
        }
        if(!ok)continue;
        array<int,128> f={};
        for(int s=0;s<(1<<n);s++)for(int i=0;i<n;i++)if(s>>i&1)f[s]|=1<<move[i];
        line_actions.push_back(f);
    }
    splits=exclusions=octets=options=allseeds=0;
    V fixed={ALL};grow(0,{},fixed);
    ck(allseeds==I(visited.size()));
    cout<<n<<" lines: "<<allseeds<<" sorted assignments, "<<exclusions+octets-splits<<" seed orbits, "
        <<options<<" initial options, "<<splits<<" splits, "<<exclusions<<" integer exclusions, "
        <<octets<<" direct octets."<<endl;
}
int main(){
    setup();first();second(true);second(false);
    cout<<"Separation attempts "<<calls<<", pivots "<<pivots<<", largest absolute witness coefficient "<<maxweight<<endl;
}
