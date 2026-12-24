"""Generate an instrumented standalone search, leaving its source untouched.
Usage: python3 replay_extra.py ../fresh_ref/standalone.cpp [--all-swaps] > extra.cpp
Compile as C++17. No solver or external witnesses needed."""
from pathlib import Path
import sys

src = Path(sys.argv[1]).read_text()
def insert(original, replacement):
    global src
    if src.count(original)!=1:
        raise ValueError("Unexpected source around " + original)
    src = src.replace(original,replacement)

insert("I calls=0,pivots=0,maxweight=0;", r"""
I calls=0,pivots=0,maxweight=0;
I first_seen=0,checked_leaves=0,checked_dots=0,checked_direct=0,seed_direct=0;
I nonempty_first=0, orbit_count=0;
""")

insert("ck(strict);return true;", r"""
            ck(strict);
            // Map the functional back into *ordinary signed incidence coordinates*.
            // The weight on coordinate zero absorbs all subtracted terms.
            array<I,14> h={};
            h[0]=11*b[m][0];
            for(int j=1;j<m;j++){
                h[0]-=b[m][j];
                h[j]=(j<7?1:-1)*b[m][j];
            }
            auto ordinary_dot=[&](int x) {
                __int128 total=0;
                for(int j=0;j<14;j++){
                    int anchor=(j<7?1:-1);
                    int support=((x>>j)&1)?anchor:-anchor;
                    total+=__int128(h[j])*(11*support+anchor);
                }
                ck(total==__int128(22)*dot(m,x));
                ck(total>=0);
                ++checked_dots;
                return total;
            };
            bool strict_projected=false;
            for(int x:must) if(ordinary_dot(x)>0)strict_projected=true;
            for(int x:may) ordinary_dot(x);
            ck(strict_projected);
            ck(find(may.begin(),may.end(),(m==7?H:ALL))!=may.end());
            ++checked_leaves;
            return true;""")

insert("if(!covered.count(mask)){",r"""++first_seen;
    if(mask!=0)++nonempty_first;
    if(!covered.count(mask)){""")
insert("ck(!F.empty() && !F6.empty());",r"""ck(!F.empty() && !F6.empty());
    ck((first_seen==I(covered.size())) && nonempty_first+1==first_seen);
    ck(initial6.size()==4 && initial7.size()==56);
    for(int t:initial6)ck((t&missing)==missing && size_of(t)==4);""")

insert("if(selected.size()==8)return true;",r"""if(selected.size()==8){
            // A direct test of affineness by recovering the binary linear code.
            // It needs no identification or classification of Fano planes.
            set<int> columns,rows;
            for(int j=0;j<14;j++){
                int col=0;
                for(int r=0;r<8;r++)col|=((decode(selected[r])>>j)&1)<<r;
                ck(size_of(col)==4);
                columns.insert(col);
            }
            ck(columns.size()==14);
            for(int x:columns)ck(columns.count(255-x)==1);
            for(int r=0;r<8;r++){
                int code=0;
                for(int c:columns)if(!(c&1))code=2*code+((c>>r)&1);
                rows.insert(code);
            }
            ck(rows.size()==8);
            for(int a:rows)for(int b:rows)ck(rows.count(a^b)==1);
            return true;
        }""")

insert("if(direct(fixed)){octets++;return;}",r"""if(direct(fixed)){
        octets++;++checked_direct;
        cout<<"Affine leaf at size "<<fixed.size()<<" (ordinary masks):";
        for(int s:fixed)cout<<" "<<decode(s);
        cout<<endl;
        return;
    }""")

insert("V pool;",r"""++orbit_count;
        if(direct(fixed))++seed_direct;
        V pool;""")
insert("ck(allseeds==I(visited.size()));",r"""ck(allseeds==I(visited.size()));
    ck(orbit_count==exclusions+octets-splits);
    cout<<"Direct seed orbits "<<seed_direct<<endl;
    orbit_count=seed_direct=0;""")
insert("ck(use!=-1);",r"""ck(use!=-1 && count(pool.begin(),pool.end(),use)==1);""")
if '--all-swaps' in sys.argv[2:]:
    insert("if(gain<0)continue;", "(void)gain; // retain all swaps, even strict improvements")
insert("setup();first();second(true);second(false);",r"""setup();first();second(true);second(false);
    cout<<"DFS first-half visits "<<first_seen<<", cross-checked integer witnesses "<<checked_leaves
        <<", signed evaluations "<<checked_dots<<", affine leaves "<<checked_direct<<endl;""")
print(src)
