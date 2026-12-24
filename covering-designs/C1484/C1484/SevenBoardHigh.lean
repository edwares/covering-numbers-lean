module
public import C1484.SevenBoardProof
public import C1484.SevenHighBudgetProof

/-! Packed transitions specialized to the profile with no degree-three column. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

def ContainsHigh (A : Array6) (z : Point) (P : Finset Point) (B : Board) : Prop :=
  ∀ X : Side, Admissible A X → (∀ i, (X i).card = if i = z then 5 else 4) →
    ∃ (σ : RowRen) (j : ℕ), B.live.testBit j = true ∧ Agrees P (read B.C j) (permSide σ X)

def highChoices (z v : Point) :=
  (allSubsets 7).filter fun c => c.card = highDeg z v

def highLane (A : Array6) (P : Finset Point) (v z : Point)
    (B T : Board) (S : List Offset) (c : Column) :=
  highBudget A P v z B.C B.n c &&& laneCheck A P v ∅ B T S c

def highCheck (A : Array6) (P : Finset Point) (v z : Point)
    (B T : Board) (S : List Offset) :=
  someBit (highChoices z v) (highLane A P v z B T S)

theorem start_high (A : Array6) (z : Point) : ContainsHigh A z ∅ start := by
  intro X _ _
  exact ⟨Equiv.refl _,0,by decide,by simp [Agrees]⟩

variable {A : Array6} {P : Finset Point} {B T : Board} {v z : Point} {S : List Offset}

theorem high_at {c : Column} {j : ℕ}
    (checked : highCheck A P v z B T S = 0)
    (live : B.live.testBit j = true) (size : c.card = highDeg z v)
    (valid : (viable A P v ∅ B.C B.n c).testBit j = true)
    (budget : (highBudget A P v z B.C B.n c).testBit j = true) :
    ∃ u, T.live.testBit u = true ∧ Agrees P (read B.C j) (read T.C u) ∧ read T.C u v = c := by
  have lt := live_lt live
  apply routedMask_at (S:=S) lt
  by_contra neg
  have clash : (highCheck A P v z B T S).testBit j = true := by
    have mc : c ∈ highChoices z v :=
      List.mem_filter.mpr ⟨mem_allSubsets _,decide_eq_true size⟩
    apply or_at.mpr
    refine ⟨_,List.mem_map.mpr ⟨c,mc,rfl⟩,?_⟩
    simp [highLane,laneCheck,Nat.testBit_and,Nat.testBit_xor,ones,Nat.testBit_two_pow_sub_one,
      live,valid,lt,budget]
    simpa using neg
  simp [checked] at clash

theorem ContainsHigh.extend (h : ContainsHigh A z P B) (ca : Common A) (fresh : v ∉ P)
    (checked : highCheck A P v z B T S = 0) : ContainsHigh A z (insert v P) T := by
  intro X good deg
  obtain ⟨σ,j,live,agree⟩ := h X good deg
  let Y := permSide σ X
  obtain ⟨τ,fix,order⟩ := order_step Y P v
  let Z := permSide τ Y
  have a : Admissible A Z :=
    (permSide_admissible τ _ Y).mpr ((permSide_admissible σ _ X).mpr good)
  have d : ∀ i, (Z i).card = if i = z then 5 else 4 := by simp [Z,Y,deg]
  have low : ∅ = lowSet Z := by
    ext i
    simp only [mem_lowSet,d]
    split <;> simp
  have old : Agrees P (read B.C j) Z := fun i hi => (agree i hi).trans (fix i hi).symm
  have sorted : OrderedStep Z P (Z v) := by
    intro r s lt tie
    exact order r s lt fun i hi => by rw [← fix i hi]; exact tie i hi
  have ok := viable_on ca a fresh low old sorted (live_lt live)
  have cap := highBudget_on ca a fresh d old (live_lt live)
  obtain ⟨u,active,prev,col⟩ := high_at checked live (d v) ok cap
  refine ⟨σ.trans τ,u,active,?_⟩
  rw [← permSide_trans]
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact col
  · exact (prev i hi).symm.trans (old i hi)

theorem ContainsHigh.finish (h : ContainsHigh A z univ B) (X : Side) (a : Admissible A X)
    (degree : ∀ i, (X i).card = if i = z then 5 else 4) : Objects B.C B.n X := by
  obtain ⟨σ,j,live,agree⟩ := h X a degree
  exact ⟨j,live_lt live,σ,fun i => agree i (mem_univ _)⟩

end C1484.Seven.Packed
