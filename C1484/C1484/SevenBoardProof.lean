module
public import C1484.SevenBoard
public import C1484.SevenViableProof

/-!
# Completeness from a chain of packed search layers

The occupied lanes on the first board suffice for the empty prefix.
At each step permute the seven private rows without changing the
assigned columns, find a live successor and extend the prefix.
The final board can use the externally supplied labeled stream if the
transition check reaches it.
-/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

def Contains (A : Array6) (D P : Finset Point) (B : Board) : Prop :=
  ∀ X : Side, Admissible A X → D = lowSet X →
    ∃ (σ : RowRen) (j : ℕ), B.live.testBit j = true ∧ Agrees P (read B.C j) (permSide σ X)

def start : Board := ⟨fun _ _ => 0,1,1⟩

theorem start_contains (A : Array6) (D : Finset Point) : Contains A D ∅ start := by
  intro X _ _
  exact ⟨Equiv.refl _,0,by decide,by simp [Agrees]⟩

variable {A : Array6} {P D : Finset Point} {B T : Board} {v : Point} {S : List Offset}

theorem Contains.extend (h : Contains A D P B) (ca : Common A) (fresh : v ∉ P)
    (checked : boardCheck A P v D B T S = 0) : Contains A D (insert v P) T := by
  intro X good low
  obtain ⟨σ,j,live,agree⟩ := h X good low
  let Y := permSide σ X
  obtain ⟨τ,fix,order⟩ := order_step Y P v
  let Z := permSide τ Y
  have a : Admissible A Z :=
    (permSide_admissible τ _ Y).mpr ((permSide_admissible σ _ X).mpr good)
  have d : D = lowSet Z := by simp [Z,Y,low]
  have old : Agrees P (read B.C j) Z := fun i hi => (agree i hi).trans (fix i hi).symm
  have sorted : OrderedStep Z P (Z v) := by
    intro r s lt tie
    exact order r s lt fun i hi => by rw [← fix i hi]; exact tie i hi
  have ok := viable_on ca a fresh d old sorted (live_lt live)
  obtain ⟨u,active,prev,col⟩ := check_at checked live (mem_choices a d v) ok
  refine ⟨σ.trans τ,u,active,?_⟩
  rw [← permSide_trans]
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact col
  · exact (prev i hi).symm.trans (old i hi)

theorem Contains.advance (h : Contains A D P B) (ca : Common A)
    (checked : boardCheck A P v D B T S = 0) (fresh : v ∉ P)
    {Q : Finset Point} (order : insert v P = Q) : Contains A D Q T :=
  order ▸ h.extend ca fresh checked

theorem Contains.finish (h : Contains A D univ B) (X : Side) (a : Admissible A X)
    (low : D = lowSet X) : Objects B.C B.n X := by
  obtain ⟨σ,j,live,agree⟩ := h X a low
  exact ⟨j,live_lt live,σ,fun i => agree i (mem_univ _)⟩

theorem Contains.none (h : Contains A D P B) (empty : B.live = 0)
    (X : Side) (a : Admissible A X) (low : D = lowSet X) : False := by
  obtain ⟨_,_,live,_⟩ := h X a low
  simp [empty] at live

end C1484.Seven.Packed
