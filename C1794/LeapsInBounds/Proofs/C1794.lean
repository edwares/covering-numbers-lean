module
public import LeapsInBounds.Proofs.C1794.Upper
public import LeapsInBounds.Proofs.C1794.ExcludeTwins
public import LeapsInBounds.Proofs.C1794.Last

/-! The covering number C(17,9,4) is 28. -/
@[expose] public section
namespace C1794
open LeapsInBounds.CoveringDesign Five

theorem interval : LowerBound 17 9 4 27 ∧ UpperBound 17 9 4 28 := ⟨lower27,upper⟩

structure Candidate (C : Common) (X Y : PrivateRows) : Prop extends Pattern C X Y where
  fewOnce : (once C).card ≤ 3
  fewForced : (forced C).card ≤ 4
  enoughIsolated : (forced C).card ≤ (isolated C).card
  pinLeft : forced C ⊆ X 0 ∩ X 1
  pinRight : forced C ⊆ Y 0 ∩ Y 1

/-- The fivefold-pair obstruction, including the necessary incidence restrictions. -/
def FiveExclusion : Prop := ∀ C X Y, Candidate C X Y → False

theorem reduce27 {B : Design} (h : IsCovering 17 9 4 B) (small : B.card ≤ 27) :
    ∃ C X Y, Candidate C X Y := by
  obtain ⟨S,hs,many⟩ := eleven h small
  obtain ⟨x,y,xy⟩ := hs.five_required many
  obtain ⟨C,X,Y,p⟩ := extract hs xy
  obtain ⟨a,b,c,d,e⟩ := screen p
  exact ⟨C,X,Y,p,a,b,c,d,e⟩

theorem lower_of_five (exclude : FiveExclusion) : LowerBound 17 9 4 28 := by
  intro B h
  by_contra! bad
  obtain ⟨C,X,Y,p⟩ := reduce27 h (by omega)
  exact exclude C X Y p

/-- The proof rules out even the weaker, unscreened pattern. -/
theorem fiveExclusion : FiveExclusion :=
  fun _ _ _ p => no_pattern p.toPattern

theorem Link.no_five {S : Matrix} (h : Link S) (i j : Point) : multL S i j ≠ 5 := by
  intro eq
  obtain ⟨_,_,_,p⟩ := extract h eq
  exact no_pattern p

theorem lower28 : LowerBound 17 9 4 28 := lower_of_five fiveExclusion

theorem upper28 : UpperBound 17 9 4 28 := upper

theorem exact_value : LowerBound 17 9 4 28 ∧ UpperBound 17 9 4 28 := ⟨lower28,upper28⟩

end C1794
