"""Local falsification tests for §§1–5. No certificate or previous scripts."""
from itertools import product, combinations, permutations
from collections import Counter,defaultdict
if not __debug__: raise RuntimeError("Enable assertions")
F=frozenset
def dot(x,y): return (x&y).bit_count()&1
def O(u): return F((j,dot(u,j)) for j in range(1,8))
old=F(map(O,range(8)))
lines=F(F((j,k,j^k)) for j,k in combinations(range(1,8),2))
positions=F.union(*old)
admissible={F(Y) for Y in combinations(positions,7) if all(F(Y)&A&B for A,B in combinations(old,2))}
alt=[]
for j,b in positions:
    retained=F(X for X in old if (j,b) not in X)
    extra=F(F({(j,b)}|set(product(L,range(2)))) for L in lines if j not in L)
    group=retained|extra
    assert len(group)==8 and all(len(x&y)==3 for x,y in combinations(group,2))
    assert all(x&y&z for x,y,z in combinations(old|extra,3))
    alt.append(group)
assert admissible==old.union(*alt)
for x,y in combinations(alt,2):
    assert min(len(a&b) for a,b in product(x,y))==2
print("masks",len(admissible),"alternatives",len(alt),"incompatible pairs",len(list(combinations(alt,2))))
# Formula (2) in labelled positions, independent marking in either copy.
def support(t,i):
    out={0 if t=="P" else 1}
    for h,c,d in product(range(1,4),range(2),range(2)):
        if dot(h,i)==dict(P=c^d,U=c,V=d)[t]: out.add(2+4*(h-1)+2*c+d)
    return F(out)
S={(t,i):support(t,i) for t,i in product("PUV",range(4))}
assert len(set(S.values()))==12
for (t,X),(u,Y) in combinations(S.items(),2):
    assert len(X&Y)==(4 if {t[0],u[0]}=={'U','V'} else 3)
assert all(X&Y&Z for X,Y,Z in combinations(S.values(),3))
def profile(a,mark):
    common=S[mark,0]
    groups=defaultdict(list)
    for (t,i),X in S.items():
        n=dict(P=4,U=a,V=4-a)[t]-int((t,i)==(mark,0))
        assert n>=0
        if n: groups[X&common].extend([(t,X-common)]*n)
    assert sum(map(len,groups.values()))==31
    return groups
def matches(A,B):
    u,v=sorted(F.union(*A)),sorted(F.union(*B))
    for perm in permutations(v):
        f=dict(zip(u,perm))
        g={t:F(f[j] for j in t) for t in A}
        if all(x in B and len(A[t])==len(B[x]) for t,x in g.items()): yield g
def pairs(A,t,u):
    return {len(x&y) for (_,x),(_,y) in product(A[t],A[u])}
def blank(A,I,J,K):
    return all(not (x&y&z) for (_,x),(_,y),(_,z) in product(A[I],J,K))
for a in range(1,4):
    A=profile(a,'U')
    tested=0
    for g in matches(A,A):
        tested+=1
        Ts={t for t in A if len(t)==3 and len(A[t])==4}
        assert len(Ts)==4
        for t in Ts:
            v,=[x for x in A if len(x)==4 and x>t]
            assert g[v]>g[t] and len(A[v])==4-a
            total=13
            for x in A:
                if x==t: continue
                special=(x==v or len(x)==7)
                assert len(t&x)==(3 if special else 1)
                assert pairs(A,t,x)==pairs(A,g[t],g[x])==({0} if special else {2})
                total+=len(A[x])*(4 if special else 2)
            assert total==73
    print("small, mark",a,"common bijections",tested)
    assert tested>0
pencils=Counter()
for a,b in product(range(5),repeat=2):
    A,B=profile(a,'P'),profile(b,'P')
    for d in [A,B]:
        del d[S['P',0]]
        assert len(d)==7 and all(len(t)==3 and len(d[t])==4 for t in d)
        for t,u in combinations(d,2):
            assert len(t&u)==1 and max(pairs(d,t,u))<=3
            if d[t][0][0]=='P' or d[u][0][0]=='P': assert pairs(d,t,u)=={2}
    first={t for t in A if A[t][0][0]=='P'}
    for g in matches(A,B):
        second={t for t in A if B[g[t]][0][0]=='P'}
        shared=first&second
        assert len(shared) in (1,3)
        pencils[len(shared)]+=1
        for I in shared:
            J,K=first-{I}
            assert blank(A,I,A[J],A[K])
            assert len(I&J&K)==1 and all(not (I&J&K&L) for L in A.keys()-first)
            for L in A.keys()-{I}:
                assert pairs(A,I,L)==pairs(B,g[I],g[L])=={2}
            # Pick on the second side. The first-side claim holds for every
            # within-line bijection, even for independently permuted copies.
            typ=next(t for t in 'PUV' if all(sum(q==t for q,_ in B[g[L]])>=2 for L in (J,K)))
            choices=[[z for z in B[g[L]] if z[0]==typ] for L in (J,K)]
            assert blank(B,g[I],*choices)
print("full over 25 ordered splits, by common pencil lines",pencils)
assert sum(pencils.values())==25*168
