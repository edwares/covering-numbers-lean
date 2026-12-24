"""Independent finite tests of lists, periodic masks, projective formulas and arithmetic."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from pathlib import Path
from math import comb
from functools import reduce
from operator import and_
import ast,re
if not __debug__: raise RuntimeError("Enable assertions")
def check(bs,k):
    v=2*k-1
    assert len(bs)==len(set(bs))==30
    assert all(len(b)==k and b<=set(range(1,v+1)) for b in bs)
    incident=[sum(1<<i for i,b in enumerate(bs) if p in b) for p in range(1,v+1)]
    hist=Counter((a&b&c&d).bit_count() for a,b,c,d in combinations(incident,4))
    assert hist[0]==0 and sum(hist.values())==comb(v,4)
    # Double count quadruples with a specified covering block.
    assert sum(n*hist[n] for n in hist)==30*comb(k,4)
    print(k,comb(v,4),"quadruples, multiplicities",dict(sorted(hist.items())))
    return comb(v,4)
print("lists")
total=0
for k in (17,21,25,29,33,37):
    lines=Path(f"../geometry/six/{2*k-1}_{k}_4.txt").read_text().splitlines()
    bs=[list(map(int,line.split())) for line in lines]
    assert all(len(b)==k for b in bs)
    total+=check([frozenset(b) for b in bs],k)
print("total",total)
lean=Path("../lean/LeapsInBounds/Proofs/QuadPlanes.lean").read_text()
masks,starts,period=[ast.literal_eval(re.search(rf"private def {w}\b.*?:=\s*(\[[\s\d,\[\]]*\])",lean)[1]) for w in ("masks","seed","period")]
assert len(set(masks))==24 and len(period)==16 and list(map(len,starts))==[17,25,29,31]
assert all(0<x<2**30 for x in masks)
for b in [*starts,period]:
    assert set(b)<=set(masks)
    counts=[sum((x>>i)&1 for x in b) for i in range(30)]
    print("periodic length",len(b),"row sizes",Counter(counts))
    assert max(counts)<=(len(b)+1)//2
sizes=Counter(reduce(and_,q).bit_count() for q in combinations_with_replacement(masks,4))
assert min(sizes)>0
print("four masks with repetition",sum(sizes.values()),sizes)
def dot(x,y): return (x&y).bit_count()%2
def merge(k):
    m,r=divmod(k,8)
    a,b=16,8
    delta=Counter({a:8*(m-(r in (0,1))),b:8*(r!=5)})
    extra={0:(range(1,16),1),1:(range(4,8),4),5:([1,2,4,8,15],4),7:(range(1,8),2)}
    H,t=extra[r]
    delta.update({h:t for h in H})
    assert min(delta.values())>=0 and sum(delta.values())==k+15 and delta[a]+delta[b]-delta[24]>=k-1
    labels=[]
    for y in range(1,32):
        W=sum(delta[h] for h in delta if dot(h,y))
        assert W>0 and W%8==0
        labels.extend([y]*(W//8-1))
    assert len(labels)==2*k-1
    B={h:frozenset(i for i,y in enumerate(labels,1) if not dot(h,y)) for h in range(1,32)}
    assert all(len(B[h])==k-delta[h] for h in B)
    joint=B.pop(a)|B.pop(b)
    bs=[joint,*B.values()]
    assert max(map(len,bs))<=k
    collisions=sum(len(x|y)<=k for x,y in combinations(bs,2))
    print("PG",k,"union",len(joint),"raw distinct",len(set(bs)),"possible padding collisions",collisions)
    if k<=25:
        padded=[x.union(sorted(set(range(1,2*k))-x)[:k-len(x)]) for x in bs]
        check(padded,k)
for k in range(13,50):
    if k%8 in (0,1,5,7): merge(k)
# Test ALL allowed mass-2 restriction profiles. No case labels assumed.
poss=[]
for t in product(range(3),repeat=7):
    if all(sum(t[j-1] for j in range(1,8) if dot(y,j))%4==0 for y in range(1,8)):
        poss.append(t)
print("R14 projected masses",Counter(map(sum,poss)))
def consistent(t,u,v):
    return all((x+y+z)%2==0 and max(x,y,z)*2<=x+y+z<=4 for x,y,z in zip(t,u,v))
for g in (0,1):
    triples={(sum(t),sum(u),sum(v)) for t,u,v in product(poss,repeat=3)
             if (sum(t)+sum(u)-sum(v)+2*g)%8==0 and consistent(t,u,v)}
    print("R14",g,"possible residues from necessary tests",sorted({(g-1-s)%8 for _,_,s in triples}))
    assert all((g-1-s)%8 in (0,1,5,7) for _,_,s in triples)
print("R16 possible residues",sorted({(1-s)%8 for s in range(0,17,4)}))
for k in [10,13,15,16,17,19,20,21,25,29,33,37,38]:
    n,d=(2*k-1)*(30*k-126), k*(2*k-7)
    assert n-29*d==2*k*k-79*k+126 and n-28*d==4*k*k-86*k+126
    print("quoted bound k,ceil,excess numerators",k,-(-n//d),n-28*d,n-29*d)
for k in range(35,43):
    gaps=[]
    for s in range(k-15,28):
        h,t=s+1,89-2*s
        assert 0<t<=3*k-16-2*s
        gaps.append(121*h*(840+h)+44*h*t+4*t*(104*(k+7)+9*t-192*(k==35))-29*(11*h+2*t)**2)
    assert max(gaps)<0
    print("frame k,largest gap",k,max(gaps))
