module

public import C1484.SevenBoardProof
public import C1484.SevenLowOrbits
public import C1484.SevenPackedAll

/-!
# From the final search board to the smaller catalog

Different lanes may use different words in the generators and different
row permutations. Each switch applies one admissible permutation to all
lanes selected by its mask. At the end each live lane must equal a left
representative entrywise. Neither a choice of words nor any sorting
algorithm is trusted.
-/
@[expose] public section
open Finset
namespace C1484.Seven

theorem Generated.trans {S : List (Equiv.Perm Point)} {g p : Equiv.Perm Point}
    (hg : Generated S g) (hp : Generated S p) : Generated S (g.trans p) := by
  induction hp with
  | refl => exact hg
  | step _ mem ih => exact ih.step mem

namespace Packed

def LeftOrbit (k : Fin 7) (X : Side) : Prop :=
  ∃ π, Generated (generators k) π ∧ Objects (data k).L (data k).m (X ∘ π)

theorem pull_orbit {k : Fin 7} {X : Side} {p : Equiv.Perm Point}
    (hp : Generated (generators k) p) (h : LeftOrbit k (X ∘ p)) :
    LeftOrbit k X := by
  obtain ⟨q,hq,obj⟩ := h
  exact ⟨q.trans p,hq.trans hp,obj⟩

structure Switch where
  idx : ℕ
  a : Fin 7
  b : Fin 7
  mask : ℕ

def cacheRow (f : Fin 7 → ℕ) := ![f 0,f 1,f 2,f 3,f 4,f 5,f 6]

@[simp] theorem cacheRow_eq (f : Fin 7 → ℕ) : cacheRow f = f := by
  apply funext
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def flipped (k : Fin 7) (s : Switch) (C : Codes) : Codes :=
  let p := walk (generators k) [s.idx]
  let τ := Equiv.swap s.a s.b
  memo fun i => cacheRow fun r => C i r ^^^ ((C i r ^^^ C (p i) (τ r)) &&& s.mask)

def switched (k : Fin 7) (l : List Switch) (C : Codes) : Codes :=
  l.foldl (fun T s => flipped k s T) C

theorem flip_at (k : Fin 7) (s : Switch) (C : Codes) (j : ℕ) :
    ∃ π, Generated (generators k) π ∧
      ∃ σ : RowRen, read (flipped k s C) j = permSide σ (read C j ∘ π) := by
  cases bit : s.mask.testBit j with
  | false =>
    refine ⟨Equiv.refl _,.refl,Equiv.refl _,?_⟩
    rw [permSide_refl]
    funext i
    ext r
    simp [flipped,read,Nat.testBit_xor,Nat.testBit_and,bit]
  | true =>
    refine ⟨_,walk_generated (generators k) [s.idx],(Equiv.swap s.a s.b).symm,?_⟩
    funext i
    ext r
    rw [permSide_mem,Equiv.symm_symm]
    simp [flipped,read,Nat.testBit_xor,Nat.testBit_and,bit]

theorem switch_at (k : Fin 7) (l : List Switch) (C : Codes) (j : ℕ) :
    ∃ π, Generated (generators k) π ∧
      ∃ σ : RowRen, read (switched k l C) j = permSide σ (read C j ∘ π) := by
  induction l generalizing C with
  | nil => exact ⟨Equiv.refl _,.refl,Equiv.refl _, (permSide_refl _).symm⟩
  | cons s l ih =>
    obtain ⟨p,hp,σ,e⟩ := flip_at k s C j
    obtain ⟨q,hq,τ,f⟩ := ih (flipped k s C)
    refine ⟨q.trans p,hq.trans hp,σ.trans τ,?_⟩
    change read (switched k l (flipped k s C)) j = _
    rw [f,e,← permSide_trans]
    rfl

def matchesAt (N : ℕ) (C L : Codes) (t : ℕ) : ℕ :=
  testAll N (List.finRange 12) fun i =>
    testAll N (List.finRange 7) fun r =>
      if (L i r).testBit t then C i r else ones N ^^^ C i r

def landingCheck (k : Fin 7) (l : List Switch) (B : Board) : ℕ :=
  let C := switched k l B.C
  let L := data k
  B.live &&& (ones B.n ^^^ someBit (List.range L.m) (matchesAt B.n C L.L))

theorem match_at {N j t : ℕ} {C L : Codes}
    (on : (matchesAt N C L t).testBit j = true) : read L t = read C j := by
  unfold matchesAt testAll at on
  obtain ⟨all,h⟩ := and_at.mp on
  funext i
  ext r
  have hit := all _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  have a := (and_at.mp hit).1 _ (List.mem_map.mpr ⟨r,List.mem_finRange _,rfl⟩)
  cases u : (L i r).testBit t <;> cases v : (C i r).testBit j <;>
    simp [Nat.testBit_xor,h,u,v,read] at a ⊢

theorem landing_at {k : Fin 7} {l : List Switch} {B : Board} {j : ℕ}
    (ok : landingCheck k l B = 0) (live : B.live.testBit j = true) :
    ∃ t, t < (data k).m ∧ read (data k).L t = read (switched k l B.C) j := by
  have h : (landingCheck k l B).testBit j = false := by simp [ok]
  have one : (ones B.n).testBit j = true := by
    simp [ones,Nat.testBit_two_pow_sub_one,live_lt live]
  simp only [landingCheck,Nat.testBit_and,live,one,Nat.testBit_xor,
    Bool.true_and,Bool.true_xor,Bool.not_eq_false'] at h
  obtain ⟨_,mem,on⟩ := or_at.mp h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  exact ⟨t,List.mem_range.mp ht,match_at on⟩

theorem land {k : Fin 7} {D : Finset Point} {l : List Switch} {B : Board}
    (ok : landingCheck k l B = 0) (full : Contains (rep k) D univ B)
    (X : Side) (a : Admissible (rep k) X) (low : D = lowSet X) :
    LeftOrbit k X := by
  obtain ⟨σ,j,live,ag⟩ := full X a low
  obtain ⟨t,ht,eq⟩ := landing_at ok live
  obtain ⟨p,hp,τ,e⟩ := switch_at k l B.C j
  have c : read B.C j = permSide σ X := funext fun i => ag i (mem_univ _)
  refine ⟨p,hp,t,ht,σ.trans τ,?_⟩
  rw [eq,e,c]
  exact fun i => congrFun (permSide_trans σ τ X) (p i)

end Packed
end C1484.Seven
