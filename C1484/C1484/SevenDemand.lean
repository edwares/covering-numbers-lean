module

public import C1484.SevenEndpoints

/-!
Invariance of residual demand under a point permutation. The final
seven obligations fix the common supports in the exact published order.
-/
@[expose] public section
open Finset
namespace C1484.Seven

theorem uncovered_move (H : Design) (e : Point ↪ Label) (π : Equiv.Perm Point)
    (q : Finset Point) :
    q ∈ uncovered H (π.toEmbedding.trans e) ↔ q.map π.toEmbedding ∈ uncovered H e := by
  simp only [uncovered,mem_filter,mem_powersetCard,subset_univ,card_map,map_map]

theorem third_move (H : Design) (e : Point ↪ Label) (π : Equiv.Perm Point)
    (i j : Point) :
    (third (uncovered H (π.toEmbedding.trans e)) i j).map π.toEmbedding =
      third (uncovered H e) (π i) (π j) := by
  ext u
  obtain ⟨k,rfl⟩ := π.surjective u
  rw [show π k ∈ _ ↔ k ∈ third (uncovered H (π.toEmbedding.trans e)) i j from
      mem_map' π.toEmbedding]
  by_cases ij : i = j
  · simp [third,ij]
  simp only [third,ite_eq_right ij,mem_filter,mem_univ,
    true_and,ne_eq,π.injective.eq_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨q,hq,hi,hj,hk⟩
    exact ⟨q.map π.toEmbedding, (uncovered_move H e π q).mp hq,
      mem_map_of_mem π.toEmbedding hi, mem_map_of_mem π.toEmbedding hj,
      mem_map_of_mem π.toEmbedding hk⟩
  · rintro ⟨s,hs,hi,hj,hk⟩
    let q := s.map π.symm.toEmbedding
    have eq : q.map π.toEmbedding = s := by
      ext u
      simp [q,mem_map_equiv]
    refine ⟨q,(uncovered_move H e π q).mpr (eq.symm ▸ hs),?_,?_,?_⟩
    · simpa [q,mem_map_equiv] using hi
    · simpa [q,mem_map_equiv] using hj
    · simpa [q,mem_map_equiv] using hk

theorem demand_move (H : Design) (e : Point ↪ Label) (π : Equiv.Perm Point) :
    (∑ i, demand (uncovered H (π.toEmbedding.trans e)) i) =
      ∑ i, demand (uncovered H e) i := by
  apply Fintype.sum_equiv π
  intro i
  unfold demand
  congr 2
  apply Fintype.sum_equiv π
  intro j
  rw [← third_move, card_map]

/-- One obligation for each representative. There is no free choice
of labeling left for the common supports. -/
def ClassDemand (k : Fin 7) : Prop :=
  ∀ (H : Design) (x y : Label), Endpoints H x y →
    ∀ e : Point ↪ Label, univ.map e = univ \ ({x,y} : Block) →
    InClass H x y e k → 27 ≤ ∑ i : Point, demand (uncovered H e) i

theorem reduction : EndpointDemand ↔ ∀ k : Fin 7, ClassDemand k := by
  constructor
  · exact fun h _ H x y hx e he _ => h H x y hx e he
  · intro checks H x y h e he
    obtain ⟨k,π,hc⟩ := normalize h he
    have he' : univ.map (π.toEmbedding.trans e) = univ \ ({x,y} : Block) := by
      rw [← map_map,map_univ_equiv,he]
    rw [← demand_move H e π]
    exact checks k H x y h _ he' hc

end C1484.Seven
