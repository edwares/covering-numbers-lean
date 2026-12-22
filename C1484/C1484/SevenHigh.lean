module
public import C1484.SevenLowOrbits

/-! The 49 available positions force the entire degree profile when
no column has weight three. We normalize the unique five by exactly
the same point orbits used for a single low column. -/
@[expose] public section
open Finset
namespace C1484.Seven

theorem degree_profile {A : Array6} {X : Side}
    (a : Admissible A X) (low : lowSet X = ∅) :
    ∃ i, (X i).card = 5 ∧ ∀ j, j ≠ i → (X j).card = 4 := by
  let f := fun i => (X i).card - 4
  have e (i : Point) : (X i).card = f i + 4 := by
    have ge := a.2.1 i
    have ne : (X i).card ≠ 3 := by intro bad; have t := mem_lowSet.mpr bad; simp [low] at t
    dsimp [f]
    omega
  have s := side_mass a.1
  simp_rw [e] at s
  rw [sum_add_distrib] at s
  have c : ∑ _i : Point, (4 : ℕ) = 48 := by simp
  rw [c] at s
  have t : ∑ i, f i = 1 := by omega
  obtain ⟨i,hi,ne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, f i ≠ 0 by omega)
  have q := sum_erase_add univ f hi
  rw [t] at q
  refine ⟨i,by rw [e]; omega,?_⟩
  intro j hj
  have z : ∑ u ∈ univ.erase i, f u = 0 := by omega
  have jz := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z j (by simp [hj])
  rw [e, jz]

theorem normalize_high {k : Fin 7} {X : Side} (a : Admissible (rep k) X)
    (low : lowSet X = ∅) :
    ∃ π, Generated (generators k) π ∧ lowSet (X ∘ π) = ∅ ∧
      ∃ i ∈ singletons k, ((X ∘ π) i).card = 5 ∧ ∀ j, j ≠ i → ((X ∘ π) j).card = 4 := by
  obtain ⟨u,hu,rest⟩ := degree_profile a low
  let π := sendLow k u u
  refine ⟨π,walk_generated _ _,?_,π.symm u,singleton_routes k u,?_,?_⟩
  · ext j
    rw [mem_lowSet,Function.comp_apply,← mem_lowSet,low]
    simp
  · simpa using hu
  · intro j ne
    exact rest _ (fun e => ne (π.eq_symm_apply.mpr e))

end C1484.Seven
