module
public import LeapsInBounds.Proofs.CoveringDesignThirteen.Bits

/-!
# Matching the eight regions determined by three distinguished columns

Repeatedly split the rows in two. Matching sizes, intersections and
triple intersection suffice to align all three columns by a bijection.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignThirteen
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]
def MatchRows (S : Finset α) (T : Finset β) (p : α → β → Prop) :=
  ∃ f : α → β, Set.InjOn f S ∧ ∀ i ∈ S, f i ∈ T ∧ p i (f i)

variable {S A D F : Finset α} {T B E G : Finset β}

theorem mergeRows {p : α → β → Prop}
    (l : MatchRows (S ∩ A) (T ∩ B) p)
    (r : MatchRows (S \ A) (T \ B) p) :
    MatchRows S T (fun i j => (i ∈ A ↔ j ∈ B) ∧ p i j) := by
  obtain ⟨f,fi,hf⟩ := l
  obtain ⟨g,gi,hg⟩ := r
  let h := fun i => if i ∈ A then f i else g i
  have ok (i) (hi : i ∈ S) : h i ∈ T ∧ (i ∈ A ↔ h i ∈ B) ∧ p i (h i) := by
    by_cases u : i ∈ A
    · obtain ⟨ht,hp⟩ := hf i (mem_inter.mpr ⟨hi,u⟩)
      rw [show h i = f i by simp [h,u]]
      exact ⟨(mem_inter.mp ht).1,iff_of_true u (mem_inter.mp ht).2,hp⟩
    · obtain ⟨ht,hp⟩ := hg i (mem_sdiff.mpr ⟨hi,u⟩)
      rw [show h i = g i by simp [h,u]]
      exact ⟨(mem_sdiff.mp ht).1,iff_of_false u (mem_sdiff.mp ht).2,hp⟩
  refine ⟨h,?_,ok⟩
  intro i hi j hj eq
  have iff := (ok i hi).2.1.trans ((eq.symm ▸ (ok j hj).2.1 : j ∈ A ↔ h i ∈ B).symm)
  by_cases u : i ∈ A
  · exact fi (mem_inter.mpr ⟨hi,u⟩) (mem_inter.mpr ⟨hj,iff.mp u⟩) (by simpa [h,u,iff.mp u] using eq)
  · have v := mt iff.mpr u
    exact gi (mem_sdiff.mpr ⟨hi,u⟩) (mem_sdiff.mpr ⟨hj,v⟩) (by simpa [h,u,v] using eq)

theorem remainder (total : S.card = T.card) (a : (S ∩ A).card = (T ∩ B).card) :
    (S \ A).card = (T \ B).card := by
  rw [card_sdiff,card_sdiff,inter_comm A,inter_comm B,a,total]

theorem remainder_inter (a : (S ∩ D).card = (T ∩ E).card)
    (b : (S ∩ A ∩ D).card = (T ∩ B ∩ E).card) :
    ((S \ A) ∩ D).card = ((T \ B) ∩ E).card := by
  rw [show (S \ A) ∩ D = (S ∩ D) \ A by ext; simp; tauto,
      show (T \ B) ∩ E = (T ∩ E) \ B by ext; simp; tauto]
  exact remainder a (by rwa [inter_assoc,inter_comm D,← inter_assoc,
    inter_assoc T,inter_comm E,← inter_assoc])

omit [DecidableEq α] [DecidableEq β] in
theorem anyRows [Inhabited β] (eq : S.card = T.card) : MatchRows S T (fun _ _ => True) := by
  let e := (equivFinOfCardEq (s := S) eq).trans (equivFinOfCardEq (s := T) rfl).symm
  classical
  let f := fun i => if hi : i ∈ S then (e ⟨i,hi⟩).val else default
  refine ⟨f,?_,?_⟩
  · intro i hi j hj he
    change i ∈ S at hi
    change j ∈ S at hj
    have : e ⟨i,hi⟩ = e ⟨j,hj⟩ := Subtype.ext (by simpa [f,hi,hj] using he)
    exact congrArg Subtype.val (e.injective this)
  · intro i hi
    simp [f,hi]

variable [Inhabited β]
theorem oneRow (total : S.card = T.card) (a : (S ∩ A).card = (T ∩ B).card) :
    MatchRows S T (fun i j => (i ∈ A ↔ j ∈ B) ∧ True) :=
  mergeRows (anyRows a) (anyRows (remainder total a))

theorem twoRows (total : S.card = T.card) (a : (S ∩ A).card = (T ∩ B).card)
    (d : (S ∩ D).card = (T ∩ E).card) (ad : (S ∩ A ∩ D).card = (T ∩ B ∩ E).card) :
    MatchRows S T (fun i j => (i ∈ A ↔ j ∈ B) ∧ (i ∈ D ↔ j ∈ E) ∧ True) :=
  mergeRows (oneRow a ad) (oneRow (remainder total a) (remainder_inter d ad))

theorem threeRows (total : S.card = T.card) (a : (S ∩ A).card = (T ∩ B).card)
    (d : (S ∩ D).card = (T ∩ E).card) (f : (S ∩ F).card = (T ∩ G).card)
    (ad : (S ∩ A ∩ D).card = (T ∩ B ∩ E).card)
    (af : (S ∩ A ∩ F).card = (T ∩ B ∩ G).card)
    (df : (S ∩ D ∩ F).card = (T ∩ E ∩ G).card)
    (adf : (S ∩ A ∩ D ∩ F).card = (T ∩ B ∩ E ∩ G).card) :
    MatchRows S T (fun i j => (i ∈ A ↔ j ∈ B) ∧ (i ∈ D ↔ j ∈ E) ∧ (i ∈ F ↔ j ∈ G) ∧ True) := by
  apply mergeRows (twoRows a ad af adf)
  refine twoRows (remainder total a) (remainder_inter d ad) (remainder_inter f af) ?_
  rw [inter_assoc,inter_assoc (T \ B)]
  rw [inter_assoc,inter_assoc T] at df
  rw [inter_assoc (S ∩ A),inter_assoc (T ∩ B)] at adf
  exact remainder_inter df adf

end LeapsInBounds.Proofs.CoveringDesignThirteen
