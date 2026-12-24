module
public import LeapsInBounds.Proofs.QuadPeak
public import LeapsInBounds.Proofs.QuadAlign
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Derive the small marked profile in one indexed link. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadPeak
open Finset QuadTrace QuadPure QuadMax QuadAlign
variable {ι : Type} [DecidableEq ι] {S : Finset ι} {R : Rows}
  {A : ι → Rows} {x : ι} {n : ℕ}

theorem transfer {p : Fin n → ι} (inj : Function.Injective p) (e : univ.image p = S)
    (f : ι → Prop) [DecidablePred f] :
    (univ.filter fun i => f (p i)).card = (S.filter f).card := by
  rw [← e,filter_image,card_image_of_injective _ inj]

theorem light {p : Fin 31 → ι} (m : Model S R A 4) (hx : x ∈ S)
    (lt : multiplicity S A x < 4) (inj : Function.Injective p)
    (out : ∀ i, p i ∈ S.erase x) :
    Nonempty (Light (fun i => A (p i)) (fun i => A x ∩ A (p i))) := by
  have im : univ.image p = S.erase x := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => out i))
    rw [card_erase_of_mem hx,m.n,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let C := fun i => A x ∩ A (p i)
  have ps (i) := (mem_erase.mp (out i)).2
  have grp (T : Rows) (t : T.card = 3) : (fibre C T).card = (group S A x T).card := by
    unfold fibre C
    rw [transfer inj im (fun i => A x ∩ A i = T),filter_erase]
    have no : x ∉ group S A x T := by
      intro h
      have e := (mem_filter.mp h).2
      rw [inter_self] at e
      have l := m.b.len _ hx
      rw [e,t] at l
      contradiction
    exact congrArg card (erase_eq_of_notMem no)
  obtain ⟨a,ha,ai⟩ := chooseFour m
  let T := fun i => A x ∩ A (a i)
  have d (i) : A x ≠ A (a i) := by
    intro h
    have := (mem_filter.mp (changePeak (ha i) hx h)).2
    omega
  have t (i) : (T i).card = 3 := by
    unfold T
    rw [inter_comm]; exact pure m (ha i) _ hx (d i)
  have diff (i j : Fin 4) (ne : i ≠ j) : (T i ∩ T j).card = 1 :=
    different m hx (ha i) (ha j) (d i) (fun e => ne (ai e.symm)) (d j)
  have mat (i) : (univ.filter fun j => T i ⊂ C j).card = 3 := by
    unfold C
    rw [transfer inj im (fun z => T i ⊂ A x ∩ A z),filter_erase]
    have h : x ∈ S.filter (fun z => T i ⊂ A x ∩ A z) := by
      apply mem_filter.mpr
      rw [inter_self]
      exact ⟨hx,inter_subset_left,fun r => by
        have := card_le_card r; rw [m.b.len x hx,t] at this; contradiction⟩
    rw [card_erase_of_mem h]
    unfold T
    rw [mates m hx (ha i) (d i)]
  have partner (i) : ∃ j, T i ⊂ C j ∧ (C j).card = 4 := by
    let D := univ.filter (fun j => T i ⊂ C j)
    have l : ¬ D.image p ⊆ copies S A x := by
      intro sub
      have no : x ∉ D.image p := by
        intro h
        obtain ⟨j,_,e⟩ := mem_image.mp h
        exact (mem_erase.mp (out j)).1 e
      have s : D.image p ⊂ copies S A x :=
        ⟨sub,fun q => no (q (mem_filter.mpr ⟨hx,rfl⟩))⟩
      have l := card_lt_card s
      rw [card_image_of_injective _ inj,show D.card = 3 from mat i] at l
      exact (Nat.not_le_of_gt lt) l
    obtain ⟨z,hz,no⟩ := not_subset.mp l
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have sub := (mem_filter.mp hj).2
    have lo := card_lt_card sub
    rw [t] at lo
    have hi : (C j).card ≤ 4 := (m.s _ hx).width _ (ps j)
      (fun e => no (mem_filter.mpr ⟨ps j,e⟩))
    exact ⟨j,sub,by omega⟩
  let v i := Classical.choose (partner i)
  have spec (i) : T i ⊂ C (v i) ∧ (C (v i)).card = 4 := Classical.choose_spec (partner i)
  refine ⟨⟨T,v,?_,?_,t,?_,mat,fun i => (spec i).1,fun i => (spec i).2,?_⟩⟩
  · intro i j h
    by_contra ne
    have l := diff i j ne
    rw [h,inter_self,t] at l
    contradiction
  · intro i j h
    by_contra ne
    have e := card_union_add_card_inter (T i) (T j)
    rw [diff i j ne,t,t] at e
    have le := card_le_card (union_subset (spec i).1.1 (h.symm ▸ (spec j).1.1 : T j ⊆ C (v i)))
    rw [(spec i).2] at le
    omega
  · intro g
    change (fibre C (T g)).card = 4
    rw [grp _ (t g)]
    exact (congrArg card (reverse m (ha g) hx (d g))).trans (four (ha g))
  intro i j n l ne
  change (fibre C (C i)).card = 4 at l
  rw [grp _ n] at l
  exact (pure m (rigidPeak m hx (ps i) lt n l) _ (ps j)
    (fun e => ne (congrArg (fun Y => A x ∩ Y) e))).le

end LeapsInBounds.Proofs.QuadPeak
