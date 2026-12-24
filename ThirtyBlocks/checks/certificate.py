"""Independently parse the generated Lean data. No project code, logs or JSON imported."""
from pathlib import Path
from ast import literal_eval
from itertools import permutations, combinations
from collections import Counter
import re
if not __debug__: raise RuntimeError("Enable assertions")
src=Path("../lean/LeapsInBounds/Proofs")
axes=[1<<i for i in range(7)]
triples={x for x in range(128) if x.bit_count()==3}
big={x for x in range(128) if x.bit_count()>=4}
table=(src/"QuadTable.lean").read_text()
for name,expected in [('axes',set(axes)),('triples',triples),('big',big)]:
    numbers=literal_eval(re.search(rf'def {name} : List Nat := (.+)',table)[1])
    assert sorted(numbers)==sorted(expected)
rows={}
kinds=Counter()
strict=[]
tangents=set()
for line in (src/"QuadRows.lean").read_text().splitlines():
    if not line.startswith('def row'): continue
    m=re.fullmatch(r'def row(\d+) : Row := ⟨(.+)⟩',line)
    i=int(m[1])
    T,d,Y,M,C,f,sharp=literal_eval(m[2].replace("false","False").replace("true","True"))
    assert i not in rows and set(T)<=triples and len(T)==len(set(T))
    assert all(a&b for a,b in combinations(T,2))
    rows[i]=set(T)
    assert all(a in axes for a,b in Y) and all(a in big and a.bit_count()==4 and b>=0 for a,b in C)
    assert len(dict(M))==len(M) and d>=0
    mix={t:([] if not d else [(8,1)] if d==1 else dict(M)[t]) for t in T}
    for terms in mix.values():
        assert sum(w for j,w in terms)==d
        assert all(j>=0 and w>=0 for j,w in terms)
        tangents.update(j for j,w in terms)
    # Expand each unit contribution, without using the generator or its minima.
    score={}
    for x in set(T)|{a for a in big if all(a&t for t in T)}:
        v=sum(-z if x&a else z for a,z in Y)
        for a,w in C: v+=w*(64*(x==a)+28*(x==127)-14)
        for t,terms in mix.items():
            if x&t==t:
                for j,w in terms: v+=w*((128*j-512)*(x==t)-4*j*j)
        score[x]=v
    assert f==min(score.values())
    if sharp:
        kinds['tight']+=1
        assert f==0 and d==1 and len(T)==7 and all((a&b).bit_count()==1 for a,b in combinations(T,2))
        assert all(v>0 or x==127 or x in T or (x.bit_count()==4 and any(x&t==t for t in T)) for x,v in score.items())
        print("sharp index, zero masks",i,sorted(x for x,v in score.items() if not v))
    else:
        kinds['exclusion' if d==0 else 'positive']+=1
        required=[127]+T
        bound=min(sum(score[x] for x in required)+(n-len(required))*f for n in range(len(required),67))
        assert bound>0
        strict.append(bound)
for j in tangents:
    for u in range(1,67):
        for g in range(u+1):
            delta=256*g*(2*g-u)-u*(g*(64*j-256)-2*j*j*u)
            assert delta==2*(16*g-j*u)**2
print("row checks",kinds,"minimum strict",min(strict),"slopes",sorted(tangents))
assert not rows[0] and set(rows)==set(range(604))
graph={}
for line in (src/"QuadTree.lean").read_text().splitlines():
    if not line.startswith("def edges"): continue
    m=re.fullmatch(r'def edges(\d+) : List Edge := \[(.*)\]',line)
    i=int(m[1])
    assert i not in graph
    graph[i]={}
    parts=re.findall(r'⟨(\d+),⟨([\d,]+)⟩,row(\d+).ts⟩',m[2])
    assert ','.join(f'⟨{t},⟨{p}⟩,row{j}.ts⟩' for t,p,j in parts)==m[2]
    for t,p,j in parts:
        p=list(map(int,p.split(',')))
        t,j=int(t),int(j)
        assert sorted(p)==axes and t not in graph[i]
        dest={sum(b for a,b in zip(p,axes) if x&a) for x in rows[i]|{t}}
        assert dest==rows[j] and len(dest)==len(rows[i])+1
        graph[i][t]=j
    assert graph[i].keys()=={x for x in triples-rows[i] if all(x&t for t in rows[i])}
reached={0}
for i in sorted(rows,key=lambda i:len(rows[i])):
    assert i in reached
    reached.update(graph[i].values())
print("reachable",len(reached),"edges",sum(map(len,graph.values())))
print("distinct labelled extensions of representatives",len({frozenset(rows[i]|{t}) for i in graph for t in graph[i]}))
# Count labelled families with an unrelated monotone recursion, no symmetry pruning.
counts=Counter()
def visit(remaining,n):
    counts[n]+=1
    for i,t in enumerate(remaining):
        visit([x for x in remaining[i+1:] if x&t],n+1)
visit(sorted(triples),0)
# Directly expand all relabelings as bit strings of families. Detect overlapping orbits.
seen=set()
by_size=Counter()
index={t:1<<i for i,t in enumerate(sorted(triples))}
for p in permutations(axes):
    action={t:index[sum(b for a,b in zip(axes,p) if t&a)] for t in triples}
    for i,T in rows.items():
        key=sum(action[t] for t in T)
        if key not in seen:
            seen.add(key)
            by_size[len(T)]+=1
        elif key in originals:
            assert originals[key]==i
    if p==tuple(axes):
        originals={sum(index[t] for t in T):i for i,T in rows.items()}
        assert len(originals)==len(rows)
assert by_size==counts
print("labelled by size",sorted(counts.items()),"total",sum(counts.values()))
