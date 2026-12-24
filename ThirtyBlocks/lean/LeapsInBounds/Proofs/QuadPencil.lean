module
public import LeapsInBounds.Proofs.QuadLight
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Two partitions of eight indices replace the classification of pairs
    of octets. Each partition consists of two fibres of four. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadPencil
open Finset QuadAlign

abbrev Idx := Fin 28
abbrev Row := Finset (Fin 33)
abbrev Map := Idx → Rows
def H (C : Map) (i : Idx) (r : Row) := through C r \ fibre C (C i)
def D (X : Map) (i : Idx) : Map := fun j => X i ∩ X j

structure Board (X C : Map) (U : Rows) (M : Idx → Prop) : Prop where
  base : U.card = 7
  part (i) : C i ⊆ U
  len (i) : (C i).card = 3
  four (i) : (fibre C (C i)).card = 4
  load (r) : r ∈ U → (through C r).card = 12
  fano (i j) : C j ≠ C i → (C i ∩ C j).card = 1
  pair (i j) : C i ≠ C j → (X i ∩ X j).card ≤ 4
  first : ∃ i j, M i ∧ M j ∧ C i ≠ C j
  equal (i j) : M i → C j = C i → X j = X i
  full (i) : (∀ j, C j = C i → X j = X i) → M i
  pure (i j) : M i → C j ≠ C i → (X i ∩ X j).card ≤ 3
  alt (i r j) : M i → r ∈ C i → j ∈ H C i r →
    (fibre (D X i) (D X i j)).card = 4 ∧ fibre (D X i) (D X i j) ⊆ H C i r
  meet (i r j l) : M i → r ∈ C i → j ∈ H C i r → l ∈ H C i r →
    D X i j ≠ D X i l → X j ∩ X l ∩ X i ⊆ {r}
  joint (i r j l) : M i → r ∈ C i → j ∈ H C i r → l ∈ H C i r →
    C j = C l → D X i j = D X i l → X j = X l

variable {X C : Map} {U : Rows} {M : Idx → Prop} {i j l : Idx} {r : Row}

theorem hmem : j ∈ H C i r ↔ r ∈ C j ∧ C j ≠ C i := by simp [H,through,fibre]

theorem partition {A : Map} {E : Finset Idx} (n : E.card = 8)
    (a : ∀ j ∈ E, (fibre A (A j)).card = 4 ∧ fibre A (A j) ⊆ E)
    (hj : j ∈ E) (hl : l ∈ E) (ne : A l ≠ A j) :
    E \ fibre A (A j) = fibre A (A l) := by
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    exact mem_sdiff.mpr ⟨(a l hl).2 hx,
      fun e => ne ((inFibre.mp hx).symm.trans (inFibre.mp e))⟩
  rw [card_sdiff_of_subset (a j hj).2,(a j hj).1,(a l hl).1,n]

theorem square {E L N : Finset Idx} (n : E.card = 8)
    (a : L ⊆ E) (b : N ⊆ E) (c : L.card = 4) (d : N.card = 4) :
    ∃ J K : Finset Idx, J.card = 2 ∧ K.card = 2 ∧ J ⊆ L ∧ K ⊆ E \ L ∧
      ∀ j ∈ J, ∀ k ∈ K, (j ∈ N ↔ k ∉ N) := by
  have u := card_union_add_card_inter L N
  have v : (E \ (L ∪ N)).card = (L ∩ N).card := by
    rw [card_sdiff_of_subset (union_subset a b)]
    omega
  by_cases e : 2 ≤ (L ∩ N).card
  · obtain ⟨J,s,h⟩ := exists_subset_card_eq e
    obtain ⟨K,t,g⟩ := exists_subset_card_eq (show 2 ≤ (E \ (L ∪ N)).card by omega)
    refine ⟨J,K,h,g,s.trans inter_subset_left,?_,?_⟩
    · intro w hw
      obtain ⟨he,no⟩ := mem_sdiff.mp (t hw)
      exact mem_sdiff.mpr ⟨he,fun l => no (mem_union_left _ l)⟩
    exact fun j hj k hk => iff_of_true (mem_inter.mp (s hj)).2
      (fun l => (mem_sdiff.mp (t hk)).2 (mem_union_right _ l))
  have l : 2 ≤ (L \ N).card := by rw [card_sdiff,inter_comm]; omega
  have k : 2 ≤ (N \ L).card := by rw [card_sdiff]; omega
  obtain ⟨J,s,h⟩ := exists_subset_card_eq l
  obtain ⟨K,t,g⟩ := exists_subset_card_eq k
  refine ⟨J,K,h,g,s.trans sdiff_subset,?_,?_⟩
  · intro w hw
    obtain ⟨hn,no⟩ := mem_sdiff.mp (t hw)
    exact mem_sdiff.mpr ⟨b hn,no⟩
  exact fun j hj k hk => iff_of_false (mem_sdiff.mp (s hj)).2
    (fun no => no (mem_sdiff.mp (t hk)).1)

variable (b : Board X C U M)
include b

theorem eight (hi : r ∈ C i) : (H C i r).card = 8 := by
  have s : fibre C (C i) ⊆ through C r := fun j hj =>
    mem_filter.mpr ⟨mem_univ _,by rw [inFibre.mp hj]; exact hi⟩
  unfold H
  rw [card_sdiff_of_subset s,b.four,b.load _ (b.part i hi)]

theorem block (j) (hj : j ∈ H C i r) :
    (fibre C (C j)).card = 4 ∧ fibre C (C j) ⊆ H C i r := by
  refine ⟨b.four j,?_⟩
  intro a ha
  rw [hmem,inFibre.mp ha]
  exact hmem.mp hj

theorem other (hi : r ∈ C i) (_hj : j ∈ H C i r) :
    ∃ l ∈ H C i r, C l ≠ C j := by
  obtain ⟨l,hl,no⟩ := exists_mem_notMem_of_card_lt_card (show
    (fibre C (C j)).card < (H C i r).card by rw [eight b hi,b.four]; decide)
  exact ⟨l,hl,fun h => no (inFibre.mpr h)⟩

theorem choice (mi : M i) (hi : r ∈ C i) : Nonempty (ChoiceAt X C r) := by
  have n := eight b hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (H C i r).card by omega)
  obtain ⟨l,hl,ne⟩ := other b hi hj
  obtain ⟨c,a⟩ := block b j hj
  obtain ⟨d,z⟩ := b.alt i r j mi hi hj
  obtain ⟨J,K,h,g,s,t,q⟩ := square n a z c d
  rw [partition n (block b) hj hl ne] at t
  refine ⟨⟨i,j,l,J,K,h,g,fun _ e => inFibre.mp (s e),fun _ e => inFibre.mp (t e),
    hi,(hmem.mp hj).1,(hmem.mp hl).1,(hmem.mp hj).2.symm,(hmem.mp hl).2.symm,ne.symm,?_,?_⟩⟩
  · intro x y hx hy
    rw [b.equal i x mi hx]
    exact b.pure i y mi (hx ▸ hy)
  intro x y u hx hy hu
  rw [b.equal i u mi hu]
  apply b.meet i r x y mi hi (a (s hx)) ((block b l hl).2 (t hy))
  intro eq
  have v := q x hx y hy
  simp only [inFibre,eq] at v
  exact (iff_not_self v)

/-- A full class in one partition is a whole class in the other.
    The same then holds for the two complementary classes. -/
theorem coincide (mi : M i) (hi : r ∈ C i) (mj : M j) (hj : j ∈ H C i r)
    (hl : l ∈ H C i r) : fibre C (C l) = fibre (D X i) (D X i l) := by
  have e : fibre C (C j) = fibre (D X i) (D X i j) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      apply inFibre.mpr
      unfold D
      rw [b.equal j a mj (inFibre.mp ha)]
    rw [(b.alt i r j mi hi hj).1,b.four]
  by_cases same : C l = C j
  · have z : D X i l = D X i j := by unfold D; rw [b.equal j l mj same]
    rw [same,z,e]
  have ne : D X i l ≠ D X i j := by
    intro h
    have g := inFibre.mpr h
    rw [← e] at g
    exact same (inFibre.mp g)
  have n := eight b hi
  have alt := fun k => b.alt i r k mi hi
  rw [← partition n (block b) hj hl same,← partition n alt hj hl ne,e]

theorem apex : ∃ r ∈ U, ∀ i, r ∈ C i → M i := by
  obtain ⟨i,j,mi,mj,d⟩ := b.first
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (C i ∩ C j).card by rw [b.fano i j d.symm]; decide)
  obtain ⟨hi,hjr⟩ := mem_inter.mp hr
  have hj := hmem.mpr ⟨hjr,d.symm⟩
  refine ⟨r,b.part i hi,?_⟩
  intro l h
  apply b.full
  intro a ha
  by_cases eq : C l = C i
  · exact (b.equal i a mi (ha.trans eq)).trans (b.equal i l mi eq).symm
  have hl := hmem.mpr ⟨h,eq⟩
  have g := inFibre.mpr ha
  have u := (block b l hl).2 g
  rw [coincide b mi hi mj hj hl] at g
  exact b.joint i r a l mi hi u hl ha (inFibre.mp g)

theorem onLine (hr : r ∈ U) (h : ∀ i, r ∈ C i → M i) (t : Row) (ht : t ∈ U) :
    ∃ l, t ∈ C l ∧ M l := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (through C r).card by rw [b.load _ hr]; decide)
  have ri := (mem_filter.mp hi).2
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (H C i r).card by rw [eight b ri]; decide)
  obtain ⟨l,hl,ne⟩ := other b ri hj
  obtain ⟨rj,d⟩ := hmem.mp hj
  obtain ⟨rl,e⟩ := hmem.mp hl
  have one (i j : Idx) (u : r ∈ C i) (v : r ∈ C j) (d : C j ≠ C i) :
      C i ∩ C j = {r} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨u,v⟩))
    rw [b.fano i j d,card_singleton]
  have n := card_union_add_card_inter (C i) (C j)
  have m := card_union_add_card_inter (C i ∪ C j) (C l)
  rw [b.fano i j d,b.len,b.len] at n
  rw [union_inter_distrib_right,one i l ri rl e,one j l rj rl ne,union_self,card_singleton,b.len] at m
  have eq : C i ∪ C j ∪ C l = U := eq_of_subset_of_card_le
    (union_subset (union_subset (b.part i) (b.part j)) (b.part l)) (by rw [b.base]; omega)
  rw [← eq] at ht
  rcases mem_union.mp ht with t|t
  · rcases mem_union.mp t with t|t
    · exact ⟨i,t,h i ri⟩
    exact ⟨j,t,h j rj⟩
  exact ⟨l,t,h l rl⟩

theorem build : Nonempty (Heavy X C U) := by
  obtain ⟨r,hr,h⟩ := apex b
  refine ⟨⟨r,hr,b.len,b.four,b.load r hr,b.pair,?_,?_,?_⟩⟩
  · intro i j hi ne
    exact b.pure i j (h i hi) ne.symm
  · intro j l i rj rl hi ne d e
    have hj := hmem.mpr ⟨rj,d⟩
    have hl := hmem.mpr ⟨rl,e⟩
    apply b.meet i r j l (h i hi) hi hj hl
    intro bad
    have eq := inFibre.mpr bad
    rw [← coincide b (h i hi) hi (h j rj) hj hl] at eq
    exact ne (inFibre.mp eq)
  intro t ht
  obtain ⟨i,hi,mi⟩ := onLine b hr h t ht
  exact choice b mi hi

end LeapsInBounds.Proofs.QuadPencil
