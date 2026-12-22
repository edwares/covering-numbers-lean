module

public import C1484.SevenRoutingProof
public import C1484.SevenRoutes

/-!
# Inclusion and generator closure, for all seven canonical catalogs

Every row permutation and every change of catalog index is checked in Lean.
Only completeness of the first-side representatives remains as a premise.
-/

@[expose] public section
namespace C1484.Seven.Packed

theorem base (k : Fin 7) :
    ∀ X, Objects (data k).L (data k).m X → Objects (data k).D (data k).n X := by
  revert k
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨inclusion_sound inc1_ok,inclusion_sound inc2_ok,inclusion_sound inc3_ok,
    inclusion_sound inc4_ok,inclusion_sound inc5_ok,inclusion_sound inc6_ok,
    inclusion_sound inc7_ok,trivial⟩

private def Closed (B : Data) (g : Equiv.Perm Point) :=
  ∀ X, Objects B.D B.n X → Objects B.D B.n (X ∘ g.symm)

theorem stable (k : Fin 7) :
    ∀ g ∈ generators k, ∀ X, Objects (data k).D (data k).n X →
      Objects (data k).D (data k).n (X ∘ g.symm) := by
  revert k
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,trivial⟩
  · change ∀ g ∈ [gen0_0,gen0_1,gen0_2,gen0_3,gen0_4], Closed c1 g
    simp only [List.forall_mem_cons]
    exact ⟨generator_sound rt1_0_ok,generator_sound rt1_1_ok,
      generator_sound rt1_2_ok,generator_sound rt1_3_ok,
      generator_sound rt1_4_ok,by simp⟩
  · change ∀ g ∈ [gen1_0,gen1_1,gen1_2,gen1_3,gen1_4], Closed c2 g
    simp only [List.forall_mem_cons]
    exact ⟨generator_sound rt2_0_ok,generator_sound rt2_1_ok,
      generator_sound rt2_2_ok,generator_sound rt2_3_ok,
      generator_sound rt2_4_ok,by simp⟩
  · change ∀ g ∈ [gen2_0,gen2_1,gen2_2,gen2_3], Closed c3 g
    simp only [List.forall_mem_cons]
    exact ⟨generator_sound rt3_0_ok,generator_sound rt3_1_ok,
      generator_sound rt3_2_ok,generator_sound rt3_3_ok,by simp⟩
  · change ∀ g ∈ [gen3_0,gen3_1,gen3_2,gen3_3], Closed c4 g
    simp only [List.forall_mem_cons]
    exact ⟨generator_sound rt4_0_ok,generator_sound rt4_1_ok,
      generator_sound rt4_2_ok,generator_sound rt4_3_ok,by simp⟩
  · change ∀ g ∈ [gen4_0,gen4_1,gen4_2,gen4_3,gen4_4,gen4_5], Closed c5 g
    simp only [List.forall_mem_cons]
    exact ⟨generator_sound rt5_0_ok,generator_sound rt5_1_ok,
      generator_sound rt5_2_ok,generator_sound rt5_3_ok,
      generator_sound rt5_4_ok,generator_sound rt5_5_ok,by simp⟩
  · change ∀ g ∈ [gen5_0,gen5_1,gen5_2], Closed c6 g
    simp only [List.forall_mem_cons]
    exact ⟨generator_sound rt6_0_ok,generator_sound rt6_1_ok,
      generator_sound rt6_2_ok,by simp⟩
  · change ∀ g ∈ [gen6_0,gen6_1,gen6_2], Closed c7 g
    simp only [List.forall_mem_cons]
    exact ⟨generator_sound rt7_0_ok,generator_sound rt7_1_ok,
      generator_sound rt7_2_ok,by simp⟩

/-- No second-side completeness theorem is required. -/
theorem blocked_of_left (k : Fin 7)
    (left : ∀ X, Admissible (rep k) X →
      ∃ π, Generated (generators k) π ∧ Objects (data k).L (data k).m (X ∘ π)) :
    PairBlocked k :=
  blocked_of_generated _ _ (generators_good k) left (base k) (stable k) (canonicalBlocked k)

end C1484.Seven.Packed
