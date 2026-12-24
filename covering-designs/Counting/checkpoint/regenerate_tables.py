"""Reproduce Data.lean and Census.lean independently of the checked-in tables.

Usage: python regenerate_tables.py OUTPUT_DIRECTORY
Only the Python standard library is needed. The generator is untrusted.
The Lean proof separately checks all the data it uses.
"""
import sys
from itertools import combinations, permutations, product
from pathlib import Path

def bits(indices):
    return sum(1 << i for i in indices)

def subsets(size):
    return [bits(s) for s in combinations(range(8), size)]

def incidence(a, family):
    return bits(i for i, b in enumerate(family) if a & b == b)

common = [7, 25, 224]
e = [a for a in subsets(2) if not any(b & a == a for b in common)]
f, t, g = subsets(4), subsets(3), subsets(5)
ct = {a: incidence(a,t) for a in f}
mt = bits(i for i,a in enumerate(t) if a not in common)
covers = [incidence(a,e) for a in f]
full = (1 << len(e)) - 1

def choices(pair):
    return [i for i, a in enumerate(f) if a & pair == pair]

def Q(j):
    """Quad index, forbidden prefix, and pair indices left uncovered."""
    prefix = 0
    for i in choices(e[j]):
        prefix |= 1 << i
        yield i, prefix, full ^ covers[i]

def traverse(sel, missing, used):
    if len(sel) == 3:
        pool = [i for i in range(70) if not used >> i & 1]
        return [sel+[i,j] for i,j in combinations(pool,2)
                if not missing & ~(covers[i] | covers[j])]
    assert missing
    return [traverse(sel+[i],missing & left,used | prefix) if not used>>i & 1 else []
            for i,prefix,left in Q(missing.bit_length()-1)]

def tree():
    return traverse([],full,0)

def info(xs):
    for a in xs:
        for b in a:
            for c in b:
                yield from c

def elements(mask):
    return [i for i in range(9) if mask>>i & 1]

def orbit(x):
    """Change the marked partner and assign the labels on the common blocks."""
    link = [a|256 for a in common] + list(x)
    for y in range(9):
        through = [a^(1<<y) for a in link if a>>y & 1]
        if len(through) != 3:
            continue
        for a,b,c in permutations(through):
            if not a & b:
                continue
            for l,r,s in product(*(permutations(elements(z)) for z in (a&~b,b&~a,c))):
                order = elements(a&b)+list(l+r+s)+[y]
                renamed = tuple(sorted(bits(j for j,i in enumerate(order) if A>>i & 1)
                                       for A in link if not A>>y & 1))
                yield renamed,order

allxs = {}
for x in sorted(tuple(sorted(f[i] for i in sel)) for sel in info(tree())):
    if x not in allxs:
        for b,p in orbit(x):
            allxs[b] = x,p
rep = sorted(set(x for x,p in allxs.values()))
assert len(rep) == 17 and len(allxs) == 1302

def record(q):
    """Pack the fields in the same mixed radix used by Search.lean."""
    rp,p = allxs[tuple(sorted(f[i] for i in q))]
    high = rep.index(rp) + 17*sum(a << (4*i) for i,a in enumerate(p))
    return q[0]+70*(q[1]+70*(q[2]+70*(q[3]*70+q[4]+4900*high)))

def trace(x):
    mask = mt
    for a in x:
        mask &= ~ct[a]
    return mask

def raw(z):
    return str(z)

def prolog(m):
 return f'''module

public import LeapsInBounds.Proofs.CoveringDesignTen.{m}

@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignTen
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
'''
def end():return '\nend LeapsInBounds.Proofs.CoveringDesignTen\n'
def listdef(n,z,lim=40):
 return 'def '+n+' : List Nat := [\n  '+',\n  '.join(', '.join(map(str,z[i:i+lim]))for i in range(0,len(z),lim))+']\n'
def kernel(d):
 y=[trace([f[i]for i in p])for p in info(d)]
 assert len(y)==len(set(y))==1302
 s=prolog('Masks')
 s+='''/-!
Each bit of a demand stands for one of the 56 triples. Each bit of
a column records a five-set containing that triple. The expansion of a
column records the three-element choices of three five-sets covering it.
-/
'''
 s+=listdef('columns',[bits(i for i,a in enumerate(g)if a&b==b)for b in t],5)
 s+=listdef('seeds',list(map(trace,rep)),4)
 for i in range(0,len(y),100):s+=listdef(f'part{i//100}',y[i:i+100],5)
 s+='def candidates := '+ ' ++ '.join('part'+str(i)for i in range(14))+'\n'
 (base/'Data.lean').write_text(s+end())

def write():
 d=tree()
 s=prolog('Data')+'''
/-!
The 19 pair constraints outside the three fixed blocks. Quads, triples
and five-sets are eight-bit masks in lexicographic order of the subsets.
Each leaf stores the five quad indices, a representative number and a
permutation of the nine points. All fields are checked in the proof.
-/
'''
 for name,z in [('edges',e),('quads',f),('triangles',t),('big',g),('missing',[524287^i for i in covers]),('single',[bits(choices(v))for v in e]),('trio',[mt&~ct[a] for a in f])]:
  s+=listdef(name,z,5 if name=='trio' else 12)
 s+=f'def initial : Nat := {mt}\n'
 s+='def options : List (List Nat) := [\n  '+',\n  '.join(raw(choices(i)) for i in e)+']\n'
 s+='def standard : List (List Nat) := [\n  '+',\n  '.join(raw(list(i)) for i in rep)+']\n'
 s+='abbrev Layer (α : Type) := List (Nat × α)\n'
 s+='abbrev Leaf := List Nat\nabbrev Tree := Layer (Layer (Layer Leaf))\n'
 def create(xs,m,u,n):
  if n==0:return raw(list(map(record,xs)))
  l=[]
  for ch,(i,ui,mi) in zip(xs,Q(m.bit_length()-1)):
   if u>>i&1:continue
   l.append('('+str(i)+', '+create(ch,m&mi,u|ui,n-1)+')')
  return '['+(',\n'+'  '*(5-n) if n>1 else ', ').join(l)+']'
 for i,(row,(a,ui,mi)) in enumerate(zip(d,Q(18))):
  s+=f'def limb{i} : Layer (Layer Leaf) :=\n  '+create(row,mi,ui,2)+'\n'
 s+='def tree : Tree := ['+', '.join(f'({a}, limb{i})'for i,(a,_,_)in enumerate(Q(18)))+']\n'
 (base/'Census.lean').write_text(s+end())

if __name__ == '__main__':
    base = Path(sys.argv[1])
    base.mkdir(parents=True, exist_ok=True)
    kernel(tree())
    write()
