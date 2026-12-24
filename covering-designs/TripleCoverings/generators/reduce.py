from tree import *
def dag(h):
 s=solve(h)
 V,U,A,encode,move,leaf,cuts,pos,term=[s[k]for k in ('V','U','A','encode','move','leaf','cuts','pos','term')]
 # orbit-reduction plus subsumption
 perms=[[1<<V.index(move(p,a))for p in V]for a in A]
 def shift(k,perm):return sum(perm[i]for i in indexes(k))
 covers=[0]*len(V); covered=[]; ids={};branch={};steps=Counter();done={}
 def ref(k):
  z=(1<<len(covered))-1
  for j in indexes(k):
   z&=covers[j]
   if not z:return None
  return covered[(z&-z).bit_length()-1]
 def base(k,data):
  if k in ids:return
  ids[k]=data
  for a,p in enumerate(perms):
   t=shift(k,p)
   if t in done:continue
   done[t]=1
   for i in indexes(t):covers[i]|=1<<len(covered)
   covered.append((k,a))
 def search(k):
  t=ref(k)
  if t:
   steps['hit']+=1
   return t
  p=leaf(k)
  if p:
   kind='p' if p in pos else 't'
   steps[kind]+=1
   base(p,(kind,));return p,0
  options=[((k&l).bit_count()*(k&r).bit_count(),(k&l).bit_count()+(k&r).bit_count(),i) for i,(l,r,a,t) in enumerate(cuts)if k&l and k&r]
  _,_,i=max(options)
  l,r,*_=cuts[i]
  L,a=search(k&~l);R,b=search(k&~r)
  wide=(shift(L,perms[a])|l)&(shift(R,perms[b])|r)
  assert wide&k==k
  steps['b']+=1
  base(wide,('b',i,L,a,R,b));return wide,0
 search(U)
 print('Reduced',len(ids),steps,'perms needed',len({a for t in ids.values() if t[0]=='b'for a in(t[3],t[5])}),flush=True)
 return s,ids,perms
if __name__=='__main__':
 for h in (1,2):dag(h)
