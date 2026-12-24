module
public import C1484.SevenMultiDefs

/-! Completeness of the normalized projected support table. -/
@[expose] public section
open Finset C1484.Seven.Packed
namespace C1484.Seven.Multi

set_option maxHeartbeats 1500000

theorem sorted_first : ∀ c ∈ allSubsets 7, c.card = 3 →
    (∀ r s : Fin 7, r < s → s ∈ c → r ∈ c) → c = first := by
  decide +kernel

theorem sorted_second : ∀ c ∈ allSubsets 7, c.card = 3 →
    (∀ r s : Fin 7, r < s → (r ∈ first ↔ s ∈ first) → s ∈ c → r ∈ c) →
    c = second (3 - (first ∩ c).card) ∨ c = first := by
  decide +kernel

theorem normalized {A : Array6} {X : Side} {x y : Point} (a : Admissible A X)
    (ne : x ≠ y) (hx : x ∈ lowSet X) (hy : y ∈ lowSet X)
    (pos : 0 < (A x ∩ A y).card) :
    ∃ Y : Side, Admissible A Y ∧ Y x = first ∧ Y y = second (A x ∩ A y).card := by
  obtain ⟨σ,_,ord⟩ := order_step X ∅ x
  let W := permSide σ X
  have ex : W x = first := by
    apply sorted_first _ (mem_allSubsets _)
    · simpa [W] using mem_lowSet.mp hx
    · exact fun r s h => ord r s h (by simp)
  obtain ⟨τ,fix,ord'⟩ := order_step W {x} y
  let Y := permSide τ W
  have ay : Admissible A Y := (permSide_admissible τ A W).mpr ((permSide_admissible σ A X).mpr a)
  have e1 : Y x = first := (fix _ (mem_singleton_self _)).trans ex
  have e2 : (Y y).card = 3 := by simpa [Y,W] using mem_lowSet.mp hy
  have sorted : ∀ r s : Fin 7, r < s → (r ∈ first ↔ s ∈ first) → s ∈ Y y → r ∈ Y y := by
    intro r s lt agree
    apply ord' r s lt
    intro i hi
    rw [mem_singleton.mp hi,ex]
    exact agree
  have exactMeet := ay.2.2 x (by rw [e1]; decide) y ne
  rw [meetings,e1] at exactMeet
  refine ⟨Y,ay,e1,?_⟩
  rcases sorted_second _ (mem_allSubsets _) e2 sorted with e | e
  · rwa [show (A x ∩ A y).card = 3 - (first ∩ Y y).card by omega]
  · rw [e,inter_self,show first.card = 3 by decide] at exactMeet
    omega

theorem table_complete {F : Domains} {Y : Side} (l : List Point)
    (h : ∀ i, Y i ∈ F i) :
    ∃ b < lanes F l, ∀ i ∈ l, ∀ r, ((table F l) i r).testBit b = true ↔ r ∈ Y i := by
  induction l with
  | nil => exact ⟨0,by simp [lanes],by simp⟩
  | cons v vs ih =>
    obtain ⟨b,blt,good⟩ := ih
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (h v)
    refine ⟨lanes F vs * j + b,?_,?_⟩
    · have le := Nat.mul_le_mul_left (lanes F vs) hj
      rw [Nat.mul_succ] at le
      rw [lanes]
      omega
    intro i hi r
    rw [table]
    dsimp only
    rw [tile_at _ hj blt, Nat.zero_add]
    by_cases e : i = v
    · subst i
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,eq]
      split <;> simp_all [ones_at blt]
    · simp only [ite_eq_right e]
      exact good i ((List.mem_cons.mp hi).resolve_left e) r

def project (X : Side) (V : Column) : Side := fun i => X i ∩ V

theorem domain_complete {A : Array6} {X : Side} {x y : Point} {B D : Column}
    (a : Admissible A X) (ne : x ≠ y) (hx : (X x).card = 3) (hy : (X y).card = 3)
    (ex : X x = B) (ey : X y = D) :
    ∀ i, project X (B ∪ D) i ∈ domain A x y B D i := by
  intro i
  by_cases ix : i = x
  · simp [domain,project,ix,ex]
  by_cases iy : i = y
  · simp [domain,project,iy,ne.symm,ey]
  let V := B ∪ D
  have sb : B ⊆ V := subset_union_left
  have sd : D ⊆ V := subset_union_right
  have cut (C : Column) (sub : C ⊆ V) : C ∩ project X V i = C ∩ X i := by
    ext r
    simp only [project,mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,sub h.1⟩⟩
  rw [domain,ite_eq_right ix,ite_eq_right iy]
  refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
  · let l := (members V).filter fun r => r ∈ X i
    refine List.mem_map.mpr ⟨l,List.mem_sublists.mpr List.filter_sublist,?_⟩
    ext r
    simp [l,V,project,and_comm]
  change (A x ∩ A i).card + (B ∩ project X V i).card = 3 ∧
      (A y ∩ A i).card + (D ∩ project X V i).card = 3 ∧ _
  rw [cut B sb,cut D sd,cut (B ∩ D) (inter_subset_left.trans sb)]
  rw [← ex, ← ey]
  refine ⟨a.2.2 x hx i (Ne.symm ix),a.2.2 y hy i (Ne.symm iy),?_⟩
  have card : ({x,y,i} : Finset Point).card = 3 := by
    rw [card_insert_of_notMem (by simp [ne,(Ne.symm ix)]),card_pair (Ne.symm iy)]
  obtain ⟨r,hr⟩|⟨r,hr⟩ := a.1.2 _ card
  · left
    simp only [insert_subset_iff,singleton_subset_iff,in_traceRow] at hr
    exact card_pos.mpr ⟨r,mem_inter.mpr ⟨mem_inter.mpr ⟨hr.1,hr.2.1⟩,hr.2.2⟩⟩
  · right
    simp only [insert_subset_iff,singleton_subset_iff,in_traceRow] at hr
    exact card_pos.mpr ⟨r,mem_inter.mpr ⟨mem_inter.mpr ⟨hr.1,hr.2.1⟩,hr.2.2⟩⟩

theorem anchored_complete {A : Array6} {X : Side} {x y : Point} {B D : Column}
    (a : Admissible A X) (ne : x ≠ y) (hx : B.card = 3) (hy : D.card = 3)
    (ex : X x = B) (ey : X y = D) (z : Point) :
    ∃ Y : Side, Admissible A Y ∧ Y x = B ∧ Y y = D ∧
      ∀ i, project Y (B ∪ D) i ∈ anchor (domain A x y B D) z B D i := by
  obtain ⟨σ,fix,ord⟩ := order_step X {x,y} z
  let Y := permSide σ X
  have ay := (permSide_admissible σ A X).mpr a
  have e1 : Y x = B := (fix _ (by simp)).trans ex
  have e2 : Y y = D := (fix _ (by simp)).trans ey
  refine ⟨Y,ay,e1,e2,?_⟩
  intro i
  have val := domain_complete ay ne ((congrArg Finset.card e1).trans hx) ((congrArg Finset.card e2).trans hy) e1 e2 i
  rw [anchor]
  split
  · rename_i iz
    subst i
    refine List.mem_filter.mpr ⟨val,decide_eq_true ?_⟩
    intro r s lt rb rd inside
    obtain ⟨sz,hs⟩ := mem_inter.mp inside
    apply mem_inter.mpr
    constructor
    · apply ord _ _ lt _ sz
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · rwa [ex]
      · rwa [ey]
    · simpa only [mem_union,rb,rd] using hs
  · exact val

end C1484.Seven.Multi
