"""Exact stress tests for Appendix A, independent of all Lean data and old code."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")
bits=[1<<i for i in range(7)]
sets={r:[x for x in range(128) if x.bit_count()==r] for r in range(8)}
lines={2**(x-1)+2**(y-1)+2**((x^y)-1) for x,y in combinations(range(1,8),2)}
def solve(cols):
    # Independent incidence columns, all seven demands equal one.
    a=[[Q(int(bool(x&b))) for x in cols]+[Q(1)] for b in bits]
    for j in range(7):
        i=next((i for i in range(j,7) if a[i][j]),None)
        if i is None: return None
        a[j],a[i]=a[i],a[j]
        a[j]=[x/a[j][j] for x in a[j]]
        for i in range(7):
            if i!=j and a[i][j]:
                a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[j])]
    return [row[-1] for row in a]
def grow(T,available):
    if len(T)==6:
        yield T
        return
    for i,x in enumerate(available):
        yield from grow(T+(x,),[y for y in available[i+1:] if x&y])
maps=[{t:sum(v for u,v in zip(bits,p) if u&t) for t in sets[3]} for p in permutations(bits)]
seen=set()
stats=Counter()
for T in grow((),sets[3]):
    stats['systems']+=1
    degrees=[sum(bool(t&b) for t in T) for b in bits]
    if min(degrees)<2 or T in seen: continue
    seen.update(tuple(sorted(p[t] for t in T)) for p in maps)
    stats['orbits with minimum degree two or more']+=1
    need=sum(b for b,n in zip(bits,degrees) if n==2)
    for C in sets[4]+sets[5]+sets[6]:
        if C&need!=need or not all(C&t for t in T): continue
        stats['LP bases tried']+=1
        weights=solve(T+(C,))
        if weights is None or min(weights)<=0 or sum(weights)<=Q(15,7): continue
        stats['qualifying bases']+=1
        assert sorted(weights)==[Q(1,5)]*3+[Q(2,5)]*4
        assert C.bit_count()==4
        assert any({p[t] for t in T}<lines for p in maps)
        L=sum(b for b,n in zip(bits,degrees) if n==2)
        assert L.bit_count()==3 and L&C==L
print("A2",stats)
assert stats["qualifying bases"]>0
# Uniform obstruction with a fixed Fano plane, fixing which line is missing
# (if one is). All larger-trace multisets are tested against remaining demands.
for missing in [0,min(lines)]:
    core=sorted(lines-{missing})
    extra=[t for t in sets[3] if not(t&missing)] if missing else []
    found=Counter()
    large={r:[x for x in sets[r] if all(x&t for t in core)] for r in (4,5,6)}
    completions=Counter()
    for h,shapes in [(1,((x,) for x in large[6])),(2,product(large[4],large[5])),(3,combinations_with_replacement(large[4],3))]:
        for B in shapes:
            need=tuple(6-sum(bool(x&b) for x in B) for b in bits)
            completions[h,need]+=1
    # Each triple occurs at most twice by the demand on it.
    for mult in product((1,2),repeat=len(core)):
        for E in [[],*([t] for t in extra)]:
            T=[t for t,m in zip(core,mult) for _ in range(m)]+E
            h=13-len(T)
            deg=tuple(sum(bool(t&b) for t in T) for b in bits)
            if not completions[h,deg]: continue
            shapes={1:((x,) for x in large[6]),2:product(large[4],large[5]),3:combinations_with_replacement(large[4],3)}[h]
            for B in shapes:
                if any(not (x&t) for x in B for t in T): continue
                if any(d+sum(bool(x&b) for x in B)!=6 for b,d in zip(bits,deg)): continue
                D=sum(x==y for x,y in combinations(T,2))
                C=sum(x&y==x for x,y in product(T,B))
                assert D>=3 and C<=(1 if missing else 3)
                found[D,C]+=1
    print("A3 missing mask",missing,"(D,C) counts",found)
# A5 sign patterns, all sets meeting the lines.
signs=Counter()
for r in (4,5,6):
    for A in sets[r]:
        if not all(t&A for t in lines): continue
        coeff=sorted((t&A).bit_count()+2-r for t in lines)
        assert sum(coeff[1:])<0
        assert coeff.count(1)==int(r==4) and coeff.count(0)=={4:3,5:2,6:0}[r]
        signs[tuple(coeff)]+=1
print("A5 coefficients",signs)
# A6–A7. Encode three colors 0..2 and their two pair choices on each side.
T=set(range(3))
def pair(c,b):
    pos={0,c+1}
    return pos if not b else set(range(4))-pos
larger=[(set(t),x,pair(x,i),y,pair(y,j)) for t in combinations(T,2)
        for x,y in product(t,repeat=2) for i,j in product((0,1),repeat=2)]
def overlap(Z,W): return sum(len(Z[i]&W[i]) for i in (0,2,4))
def loss2(color,side,Z,W): # twice the loss on an opposite line
    return int(color in W[0])+len(W[side]-Z[side])-1
A,B=Counter(),Counter()
for Z in larger:
    used,a,X,b,Y=Z
    e,=T-used
    for c,i,j in product(T,range(2),range(2)):
        n=int(c in used)+len(X&pair(c,i))+len(Y&pair(c,j))
        if a!=b and (c==e or (c==a and X!=pair(c,i)) or (c==b and Y!=pair(c,j))):
            assert n==2
        if a==b==c and X!=pair(c,i) and Y!=pair(c,j): assert n==1
    for W in larger:
        l=loss2(a,2,Z,W)+loss2(b,4,Z,W)
        if a!=b:
            l+=2*(e in W[0])
            if Z==W: assert l==0
            assert 0<=l<=4 and (l<4 or overlap(Z,W)==2)
            A[l]+=1
        else:
            l-=2*(a in W[0])
            if Z==W: assert l==-2
            if l==2:
                assert W[1]==W[3]==a and W[2]!=X and W[4]!=Y
                if overlap(Z,W)>=2: assert W[0]==used
            else: assert l<=int(W[1]!=W[3])
            B[l]+=1
print("A7 doubled coefficients A,B",A,B)
# A9, all 3 by 3 supports, without weights.
n=0
for rows in product(range(1,8),repeat=3):
    if rows[0]|rows[1]|rows[2]!=7 or any((i|j).bit_count()<2 for i,j in combinations(rows,2)): continue
    assert any(all(x&y for x,y in zip(rows,p)) for p in permutations([1,2,4]))
    n+=1
print("A9 matching supports",n)
# A10 six members and all possible residual members.
t={0}
T={0,1,2}
R,r,U,u,E=[{a,a+1} for a in range(3,13,2)]
six=[T|R|r,T|R|E,T|U|u,t|R|U|u,t|r|E|U,t|r|E|u]
assert sorted(len(x&y) for x,y in combinations(six,2))==[3]*12+[5]*3
remain=[set(s) for s in combinations(range(1,14),7) if all(len(set(s)&x)==3 for x in six)]
assert remain and all(13 in s for s in remain)
print("A10 residual masks",len(remain),"all contain d")
