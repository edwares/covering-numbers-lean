"""Print the decision tree and checked subtrees in CoveringDesignSeven/Cases.lean.
For each live set of possible triples, search for a shape certificate.
If none is available, split on the triple disjoint from the most alternatives.
Only the Lean proof is trusted. Python selects the tree and its witnesses.
"""
t=[x for x in range(128) if x.bit_count()==3]
def fl(ls):return sum(1<<t.index(z) for z in ls)
pool=(1<<35)-1
adj=[fl([y for y in t if not x&y]) for x in t]
row=[fl([y for y in t if y>>i&1]) for i in range(7)]
joint=[fl([y for y in t if (x&y).bit_count()>=2]) for x in t]
def ind(m):
 while m:
  b=m&-m;yield b.bit_length()-1;m-=b
sp=[(p,fl([x for x in t if (x&p).bit_count()>=2]))for p in range(128) if p.bit_count()==4]
def leaf2(m):
 for i,r in enumerate(row):
  if (m&r).bit_count()<=1:return (0,i)
  z=m&~r
  if z.bit_count()<=1 or z.bit_count()==2 and all(z&~joint[j]==0 for j in ind(z)):return (1,i)
 for p,a in sp:
  if not m&a:return (2,p)
 if m.bit_count()<=7 and all((m&fl([y for y in t if x&y==y])).bit_count()<=1 for x in range(128) if x.bit_count()==4):return (3,0)
 for j,q in enumerate(t):
  if m&joint[j]==0 and sum((m&row[i]).bit_count() for i in ind(q))<=6:return (4,q)
def tree(m):
 z=leaf2(m)
 if z:
  d,i=z
  if d==0:
   a=next((t[j] for j in ind(m&row[i])),7)
   return [(d+i*8+a*64)]
  if d==1:
   y=[t[j] for j in ind(m&~row[i])]
   a=y[0] if y else 7;b=y[1] if len(y)==2 else a
   return [d+i*8+a*64+b*8192]
  return [d+i*8]
 j=max(ind(m),key=lambda i:(m&adj[i]).bit_count())
 left=tree(m&~(1<<j))
 return [5+t[j]*8+1024*len(left)]+left+tree(m&~adj[j])
def bits(m):return sum(1<<t[i] for i in ind(m))
nodes=[]
def branch(m,mask):
 x=tree(m)
 if len(x)<220:
  j=str(len(nodes))
  b='0x'+''.join('%06x'%v for v in x[::-1])
  nodes.append('def branch'+j+' : Tree := unpack 32\n  '+b+'\n\ntheorem part'+j+' : check branch'+j+' '+hex(mask)+' = true := by decide +kernel\n')
  return 'branch'+j,'part'+j
 j=max(ind(m),key=lambda i:(m&adj[i]).bit_count())
 a,b=branch(m&~(1<<j),mask&~(1<<t[j]))
 c,d=branch(m&~adj[j],mask&bits(pool&~adj[j]))
 return '(.fork '+str(t[j])+' '+a+' '+c+')','(join '+str(t[j])+' '+hex(mask)+' '+b+' '+d+')'
if __name__=='__main__':
 final, proof=branch(pool,2**128-1)
 print('''theorem join (j m : ℕ) {l r : Tree} (a : check l (m &&& without j) = true)
    (b : check r (m &&& keep j) = true) : check (.fork j l r) m = true := by
  rw [check,a,b]; rfl
''')
 print('\n'.join(nodes))
 print('def tree : Tree :=\n  '+final.replace(' (.fork','\n    (.fork'))
 print('\ntheorem checked : check tree allBits = true :=\n  '+proof.replace(' (join','\n    (join'))
