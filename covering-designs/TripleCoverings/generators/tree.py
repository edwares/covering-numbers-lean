import sys
from pathlib import Path
lib=Path(__file__).resolve().parent.parent/'verification'
sys.path.append(str(lib))
from verify import *
from collections import defaultdict
from functools import lru_cache
def indexes(x):
 while x:
  v=x&-x;yield v.bit_length()-1;x-=v
def solve(h):
 sig,R=geometry(h);n=len(sig)
 G=graph(h);V=sorted(G);U=2**len(V)-1
 W=json.loads((lib/'separators.json').read_text())[str(h)]
 def encode(S):return sum(1<<V.index(i)for i in S)
 P=actions(h,V)
 def extend(a,b):return tuple(a[b[i]] for i in range(n))
 maps=[]
 for i,j in combinations(range(n),2):
  if sig[i]==sig[j]:
   f=list(range(n));f[i],f[j]=j,i;maps.append(tuple(f))
 for mask in (3,6):
  def swap(r):return r^mask if (r&mask).bit_count()==1 else r
  maps.append(tuple([i for i,s in enumerate(sig)if s==swap(r)][sig[:j].count(r)] for j,r in enumerate(sig)))
 A=[tuple(range(n))];seen=set(A)
 for a in A:
  for b in maps:
   c=extend(a,b)
   if c not in seen:seen.add(c);A.append(c)
 def move(p,a):return sum(1<<a[i] for i in indexes(p))
 def reweight(w,a):return tuple(w[a.index(i)] for i in range(n))
 pos={};term={};reps=[];labels=[]
 for (c,_),w in zip(representatives(h),W):
  if w is None:reps.append(c)
  else:
   good=[p for p in V if sum(w[i]for i in indexes(p))>=0]
  for ai,a in enumerate(A):
   if w is None:term[encode(move(p,a)for p in c)]=(len(reps)-1,ai)
   else:pos[encode(move(p,a) for p in good)]=reweight(w,a)
 print('N',n,'G',len(A),'pos',len(pos),'term',len(term),flush=True)
 cuts=[]
 for a in R:
  for p in sorted({a&v for v in V}):
   q=p^a
   if p>q:continue
   l=encode(v for v in V if v&a==p);r=encode(v for v in V if v&a==q)
   if l and r:cuts.append((l,r,a,p))
 print('cuts',len(cuts),flush=True)
 ids=[*pos,*term]
 # index of leaves by coverage of a vertex
 covers=[0]*len(V)
 for j,k in enumerate(ids):
  for i in indexes(k):covers[i]|=1<<j
 allc=(1<<len(ids))-1
 def leaf(k):
  rem=allc
  for i in indexes(k):
   rem&=covers[i]
   if not rem:return None
  return ids[(rem&-rem).bit_length()-1]
 used=Counter();nodes={};counts=Counter()
 def search(k):
  if k in nodes:return
  p=leaf(k)
  if p:
   kind='p' if p in pos else 't'
   counts[kind]+=1;nodes[k]=(kind,p);used[p]+=1;return
  options=[((k&l).bit_count()*(k&r).bit_count(),(k&l).bit_count()+(k&r).bit_count(),i) for i,(l,r,a,t) in enumerate(cuts)if k&l and k&r]
  _,_,i=max(options)
  l,r,*_=cuts[i]
  search(k&~l);search(k&~r)
  nodes[k]=('b',i);counts['b']+=1
 search(U);print('nodes',len(nodes),counts,'diff',len(used), 'max',used.most_common(2))
 return locals()
if __name__=='__main__':
 for h in (1,2):solve(h)
