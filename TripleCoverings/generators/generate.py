from reduce import *
from functools import lru_cache
folder=Path(__file__).resolve().parent
where=folder/'generated'
where.mkdir(exist_ok=True)
@lru_cache(None)
def info(h):
 s,ids,perms=dag(h)
 return ([s[k] for k in ('V','U','A','cuts','pos','term','reps')],ids,perms)
def s0(h):return geometry(h)[1][0]
def gen(h):
 (V,U,A,cuts,pos,term,reps),ids,perms=info(h)
 def col(k):return [V[i] for i in indexes(k)]
 def big(k):return sum(1<<v for v in col(k))
 need=sorted({a for t in ids.values() if t[0]=='b'for a in(t[3],t[5])}|{term[k][1] for k,t in ids.items() if t[0]=='t'})
 names={k:f'n{h}_{ix}'for ix,k in enumerate(ids)}
 def head(imports):return 'module\n'+''.join('public import TripleCover.'+imp+'\n'for imp in imports)+'@[expose] public section\nnamespace TripleCover.Search\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n'
 def footer():return 'end TripleCover.Search\n'
 base=head(['Branch']);lines=''
 for a in need:
  l=list(A[a])+list(range(len(A[a]),13))
  base+=f'theorem perm{h}_{a} : Legal {h} {l} := by decide +kernel\n'
 base+=footer()
 (where/f'Perm{h}.lean').write_text(base)
 cases=head(['Dual',f'Perm{h}','Terminal'])
 steps=[]
 for k,(kind,*t) in ids.items():
  tag=f'theorem {names[k]} : Excl {h} {big(k)} :=\n  '
  if kind=='p':
   w=list(pos[k])+[0]*(13-len(pos[k]))
   cases+=tag+f'dual (h := {h}) {col(k)} {w} (by decide +kernel)\n'
  elif kind=='t':
   i,j=term[k]
   cases+=tag+f'branch end{h}_{i} end{h}_{i} perm{h}_{j} perm{h}_{j} {col(k)} {s0(h)} 0 (by decide) (by decide +kernel)\n'
  else:
   i,L,a,R,b=t
   l,r,mark,p=cuts[i]
   steps.append(tag+f'branch {names[L]} {names[R]} perm{h}_{a} perm{h}_{b} {col(k)} {mark} {p} (by decide) (by decide +kernel)\n')
 (where/f'Leaves{h}.lean').write_text(cases+footer())
 chunksize=80
 for start in range(0,len(steps),chunksize):
  i=start//chunksize
  prev=f'Dag{h}_{i-1}'if i else f'Leaves{h}'
  final=''
  if start+chunksize>=len(steps):
   final=f'theorem root{h} : Excl {h} (pack {V}) := {names[U]}\n'
  (where/f'Dag{h}_{i}.lean').write_text(head([prev])+''.join(steps[start:start+chunksize])+final+footer())
 print('surv index',[(term[k],col(k))for k,v in ids.items() if v[0]=='t'])
