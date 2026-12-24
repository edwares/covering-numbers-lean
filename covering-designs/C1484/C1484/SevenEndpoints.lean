module

public import C1484.SevenClasses
public import C1484.Reduction

/-! From an arbitrary endpoint family to the seven common arrays. -/
@[expose] public section
open Finset
namespace C1484.Seven

def columns (R : Index → Finset Vertex) : Array6 :=
  fun i => univ.filter fun r => i ∈ R r

theorem entry (R : Index → Finset Vertex) (i : Vertex) (r : Index) :
    r ∈ columns R i ↔ i ∈ R r := by simp [columns]

theorem from_pairs {R : Index → Finset Vertex} (size : ∀ r, (R r).card = 6)
    (cov : ∀ i j : Vertex, i ≠ j → ∃ r, i ∈ R r ∧ j ∈ R r) : Common (columns R) := by
  have ge (i : Vertex) : 3 ≤ (columns R i).card := by
    let rest := fun r => (R r).erase i
    have all : univ.erase i ⊆ (columns R i).biUnion rest := by
      intro j hj
      have ne := (mem_erase.mp hj).1
      obtain ⟨r,hi,hj'⟩ := cov i j ne.symm
      exact mem_biUnion.mpr ⟨r,(entry R i r).mpr hi,mem_erase.mpr ⟨ne,hj'⟩⟩
    have bound : ∀ r ∈ columns R i, (rest r).card ≤ 5 := by
      intro r hr
      unfold rest
      rw [card_erase_of_mem ((entry R i r).mp hr),size]
    have le := (card_le_card all).trans (card_biUnion_le_card_mul _ rest _ bound)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
    omega
  have total : (∑ i, (columns R i).card) = 36 := by
    simp only [columns,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    have one (r : Index) : (∑ i, if i ∈ R r then 1 else 0) = 6 := by
      rw [← sum_filter, ← card_eq_sum_ones]
      simpa using size r
    simp_rw [one]
    rw [sum_const,card_univ,Fintype.card_fin]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro i
    have cmp : ∀ j ∈ (univ : Finset Vertex), 3 ≤ (columns R j).card := fun j _ => ge j
    symm
    apply (sum_eq_sum_iff_of_le cmp).mp _ i (mem_univ _)
    rw [total,sum_const,card_univ,Fintype.card_fin]
    rfl
  · intro r
    simp [entry,size]
  · intro i j
    by_cases eq : i = j
    · subst j
      obtain ⟨r,hr⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (ge i))
      exact ⟨r,hr,hr⟩
    obtain ⟨r,hi,hj⟩ := cov i j eq
    exact ⟨r,(entry _ _ _).mpr hi,(entry _ _ _).mpr hj⟩

theorem six_rows {H : Design} {x y : Label} (h : Endpoints H x y) :
    (through H {x,y}).card = 6 := by
  obtain ⟨_,sz,dx,dy,blocks,_⟩ := h
  have u : through H {x} ∪ through H {y} = H := by
    ext b
    simp only [through,mem_union,mem_filter,singleton_subset_iff]
    exact ⟨fun h => h.elim And.left And.left,fun hb =>
      (blocks b hb).2.imp (fun hi => ⟨hb,hi⟩) (fun hi => ⟨hb,hi⟩)⟩
  have v : through H {x} ∩ through H {y} = through H {x,y} := by
    ext b
    simp only [through,mem_inter,mem_filter,insert_subset_iff,singleton_subset_iff]
    tauto
  have sum := card_union_add_card_inter (through H {x}) (through H {y})
  unfold degree at dx dy
  rw [u,v,dx,dy,sz] at sum
  omega

def core (e : Point ↪ Label) (a : Index ↪ Block) : Array6 :=
  columns fun r => restrictRow e (a r)

theorem core_entry (e : Point ↪ Label) (a : Index ↪ Block) (i : Vertex) (r : Index) :
    r ∈ core e a i ↔ e i ∈ a r := by
  simp [core,entry,restrictRow]

theorem core_common {H : Design} {x y : Label} (h : Endpoints H x y)
    {e : Point ↪ Label} (he : univ.map e = univ \ ({x,y} : Block))
    {a : Index ↪ Block} (ha : univ.map a = through H {x,y}) : Common (core e a) := by
  obtain ⟨xy,_,_,_,rows,cover⟩ := h
  apply from_pairs
  · intro r
    have mem : a r ∈ through H {x,y} := ha ▸ mem_map_of_mem a (mem_univ r)
    obtain ⟨hb,sub⟩ := mem_filter.mp mem
    rw [← card_map (f:=e),restrictMap he,card_sdiff_of_subset sub,(rows _ hb).1,card_pair xy]
  · intro i j ne
    let t := ({i,j} : Finset Point).map e
    have nox : x ∉ t := avoid he (mem_insert_self ..) _
    have noy : y ∉ t := avoid he (mem_insert_of_mem (mem_singleton_self y)) _
    have n : (insert x (insert y t)).card = 4 := by
      rw [card_insert_of_notMem (by simp [xy,nox]),card_insert_of_notMem noy]
      unfold t
      rw [card_map,card_pair ne]
    obtain ⟨b,hb,sub⟩ := cover _ n (.inl (mem_insert_self ..))
    obtain ⟨bx,by',bt⟩ := (show x ∈ b ∧ y ∈ b ∧ t ⊆ b from by
      simpa only [insert_subset_iff] using sub)
    have sel : b ∈ through H {x,y} := mem_filter.mpr ⟨hb,
      insert_subset_iff.mpr ⟨bx,singleton_subset_iff.mpr by'⟩⟩
    rw [← ha] at sel
    obtain ⟨r,_,rfl⟩ := mem_map.mp sel
    refine ⟨r,mem_filter.mpr ⟨mem_univ _,bt ?_⟩,mem_filter.mpr ⟨mem_univ _,bt ?_⟩⟩
    · exact mem_map_of_mem e (mem_insert_self ..)
    · exact mem_map_of_mem e (mem_insert_of_mem (mem_singleton_self _))

/-- For any ordering of the six rows and twelve remaining points the
original family belongs to exactly one orbit. -/
theorem endpoint_classification {H : Design} {x y : Label} (h : Endpoints H x y)
    {e : Point ↪ Label} (he : univ.map e = univ \ ({x,y} : Block))
    {a : Index ↪ Block} (ha : univ.map a = through H {x,y}) :
    ∃! k : Fin 7, Iso (core e a) (rep k) :=
  classification (core_common h he ha)

/-- The precise point and row order in the supplement, after reindexing. -/
def InClass (H : Design) (x y : Label) (e : Point ↪ Label) (k : Fin 7) : Prop :=
  ∃ a : Index ↪ Block, univ.map a = through H {x,y} ∧ core e a = rep k

theorem normalize {H : Design} {x y : Label} (h : Endpoints H x y)
    {e : Point ↪ Label} (he : univ.map e = univ \ ({x,y} : Block)) :
    ∃ (k : Fin 7) (π : Equiv.Perm Point), InClass H x y (π.toEmbedding.trans e) k := by
  let t : Index ≃ ↥(through H {x,y}) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (six_rows h))).symm
  let a : Index ↪ Block := t.toEmbedding.trans (Function.Embedding.subtype _)
  have ha : univ.map a = through H {x,y} := by
    ext b
    constructor
    · intro hb
      obtain ⟨r,_,rfl⟩ := mem_map.mp hb
      exact (t r).property
    · intro hb
      refine mem_map.mpr ⟨t.symm ⟨b,hb⟩,mem_univ _,?_⟩
      exact congrArg Subtype.val (t.apply_symm_apply ⟨b,hb⟩)
  obtain ⟨k,⟨p,π,iso⟩,_⟩ := endpoint_classification h he ha
  refine ⟨k,π.symm,p.symm.toEmbedding.trans a,?_,?_⟩
  · rw [← map_map,map_univ_equiv,ha]
  · funext i
    ext r
    have eq := iso (π.symm i) (p.symm r)
    simpa only [core_entry,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
      Equiv.apply_symm_apply] using eq

end C1484.Seven
