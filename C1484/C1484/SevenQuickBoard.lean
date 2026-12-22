module
public import C1484.SevenBoardHigh
public import C1484.SevenFastProof

/-! Equivalent transition requirement using the smaller four-entry circuit. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

def quickLane (A : Array6) (P : Finset Point) (v z : Point)
    (B T : Board) (S : List Offset) (c : Column) :=
  let use := B.live &&& quick A P v z B.C B.n c
  use &&& (ones B.n ^^^ routedMask P v B T S c)

def quickCheck (A : Array6) (P : Finset Point) (v z : Point)
    (B T : Board) (S : List Offset) :=
  someBit (highChoices z v) (quickLane A P v z B T S)

variable {A : Array6} {P : Finset Point} {B T : Board} {v z : Point} {S : List Offset}

theorem quick_at {c : Column} {j : ℕ}
    (checked : quickCheck A P v z B T S = 0)
    (live : B.live.testBit j = true) (size : c.card = highDeg z v)
    (valid : (quick A P v z B.C B.n c).testBit j = true) :
    ∃ u, T.live.testBit u = true ∧ Agrees P (read B.C j) (read T.C u) ∧ read T.C u v = c := by
  have lt := live_lt live
  apply routedMask_at (S:=S) lt
  by_contra neg
  have clash : (quickCheck A P v z B T S).testBit j = true := by
    have mc : c ∈ highChoices z v :=
      List.mem_filter.mpr ⟨mem_allSubsets _,decide_eq_true size⟩
    apply or_at.mpr
    refine ⟨_,List.mem_map.mpr ⟨c,mc,rfl⟩,?_⟩
    simp [quickLane,Nat.testBit_and,Nat.testBit_xor,ones,Nat.testBit_two_pow_sub_one,
      live,valid,lt]
    simpa using neg
  simp [checked] at clash

theorem ContainsHigh.extendQuick (h : ContainsHigh A z P B) (ca : Common A) (fresh : v ∉ P)
    (checked : quickCheck A P v z B T S = 0) : ContainsHigh A z (insert v P) T := by
  intro X good deg
  obtain ⟨σ,j,live,agree⟩ := h X good deg
  let Y := permSide σ X
  obtain ⟨τ,fix,order⟩ := order_step Y P v
  let Z := permSide τ Y
  have a : Admissible A Z :=
    (permSide_admissible τ _ Y).mpr ((permSide_admissible σ _ X).mpr good)
  have d : ∀ i, (Z i).card = if i = z then 5 else 4 := by simp [Z,Y,deg]
  have old : Agrees P (read B.C j) Z := fun i hi => (agree i hi).trans (fix i hi).symm
  have sorted : OrderedStep Z P (Z v) := by
    intro r s lt tie
    exact order r s lt fun i hi => by rw [← fix i hi]; exact tie i hi
  have ok := quick_on ca a fresh d old sorted (live_lt live)
  obtain ⟨u,active,prev,col⟩ := quick_at checked live (d v) ok
  refine ⟨σ.trans τ,u,active,?_⟩
  rw [← permSide_trans]
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact col
  · exact (prev i hi).symm.trans (old i hi)

end C1484.Seven.Packed
