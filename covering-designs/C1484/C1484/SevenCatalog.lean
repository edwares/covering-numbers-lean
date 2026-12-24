module
public import C1484.SevenSearch

/-!
# A complete executable catalog at fixed point labels

For each of the seven common arrays, list every side up to reindexing
its seven rows. The seven point orders only guide the search. They are
checked to list each of the twelve points exactly once. The resulting
catalog is not identified with an externally generated list in this file.
-/
@[expose] public section
open Finset
namespace C1484.Seven

def baseOrder : Fin 7 → List Point := ![
  [0,3,6,9,1,4,7,10,2,5,8,11],
  [0,3,6,10,1,4,7,11,2,5,8,9],
  [0,3,7,10,1,4,8,9,2,6,11,5],
  [0,3,7,9,1,4,8,10,2,5,6,11],
  [0,3,7,11,1,4,6,5,9,2,8,10],
  [0,4,8,2,6,10,1,5,9,3,7,11],
  [0,4,6,3,7,10,1,8,11,2,5,9]]

theorem order_complete : ∀ k, (baseOrder k).Nodup ∧ (baseOrder k).toFinset = univ := by
  decide +kernel

def pointOrder (k : Fin 7) (D : Finset Point) : List Point :=
  let p := fun i => decide (i ∈ D)
  (baseOrder k).filter p ++ (baseOrder k).filter (fun i => !(p i))

theorem order_remaining (k : Fin 7) (D : Finset Point) :
    Remaining ∅ (pointOrder k D) := by
  have perm : (pointOrder k D).Perm (baseOrder k) :=
    List.filter_append_perm (fun i => decide (i ∈ D)) (baseOrder k)
  refine ⟨perm.symm.nodup (order_complete k).1,by simp,?_⟩
  rw [empty_union,← (order_complete k).2]
  ext i
  simpa only [List.mem_toFinset] using perm.mem_iff (a := i)

def branch (k : Fin 7) (D : Finset Point) : List Side :=
  search (rep k) D ∅ (fun _ => ∅) (pointOrder k D)

def catalogList (k : Fin 7) : List Side := (allSubsets 12).flatMap (branch k)

def catalog (k : Fin 7) : Finset Side := (catalogList k).toFinset

theorem branch_sound (k : Fin 7) (D : Finset Point) {X : Side} (m : X ∈ branch k D) :
    Admissible (rep k) X :=
  search_sound (representatives k) (prefix_start _ (fun _ => ∅)) (order_remaining k D)
    (D := D) m

theorem branch_complete (k : Fin 7) (X : Side) (h : Admissible (rep k) X) :
    ∃ σ : RowRen, permSide σ X ∈ branch k (lowSet X) :=
  search_complete (representatives k) h rfl
    (show Agrees ∅ (fun _ => ∅) X by simp [Agrees]) (order_remaining k _)

theorem catalog_mem {k : Fin 7} {X : Side} :
    X ∈ catalog k ↔ ∃ D, X ∈ branch k D := by
  simp only [catalog,List.mem_toFinset,catalogList,List.mem_flatMap,mem_allSubsets,true_and]

theorem catalog_sound (k : Fin 7) (X : Side) (m : X ∈ catalog k) : Admissible (rep k) X := by
  obtain ⟨D,m⟩ := catalog_mem.mp m
  exact branch_sound k D m

theorem catalog_complete (k : Fin 7) (X : Side) (h : Admissible (rep k) X) :
    ∃ Y ∈ catalog k, ∃ σ : RowRen, ∀ i, Y i = (X i).map σ.toEmbedding := by
  obtain ⟨σ,m⟩ := branch_complete k X h
  exact ⟨permSide σ X,catalog_mem.mpr ⟨lowSet X,m⟩,σ,fun _ => rfl⟩

theorem catalog_iff (k : Fin 7) (X : Side) :
    Admissible (rep k) X ↔ ∃ σ : RowRen, permSide σ X ∈ catalog k := by
  constructor
  · intro h
    obtain ⟨σ,m⟩ := branch_complete k X h
    exact ⟨σ,catalog_mem.mpr ⟨_,m⟩⟩
  · rintro ⟨σ,m⟩
    exact (permSide_admissible σ _ X).mp (catalog_sound k _ m)

def CatalogBlocked (k : Fin 7) : Prop :=
  ∀ X ∈ catalog k, ∀ Y ∈ catalog k, ∀ R : Rows, (∀ u, (R u).card = 8) →
    ¬ covers R (missed (rep k) X Y)

theorem catalog_blocked_iff (k : Fin 7) : CatalogBlocked k ↔ PairBlocked k := by
  constructor
  · intro checked X Y hx hy R sz cov
    obtain ⟨σ,m⟩ := (catalog_iff k X).mp hx
    obtain ⟨τ,n⟩ := (catalog_iff k Y).mp hy
    apply checked _ m _ n R sz
    rwa [permSide_missed]
  · exact fun h X hx Y hy => h X Y (catalog_sound k X hx) (catalog_sound k Y hy)

end C1484.Seven
