module

public import C1484.SevenExtension
public import C1484.SevenDemand

/-!
# Extracting both seven-row extensions, with a shared labeling

All rows through exactly one marked point are retained, in any order.
The common array is kept fixed when the two sides are interchanged.
-/
@[expose] public section
open Finset
namespace C1484.Seven

def onlyRows (H : Design) (x y : Label) : Design :=
  through H {x} \ through H {x,y}

theorem only_mem {H : Design} {x y : Label} {b : Block} :
    b ∈ onlyRows H x y ↔ b ∈ H ∧ x ∈ b ∧ y ∉ b := by
  simp only [onlyRows,through,mem_sdiff,mem_filter,insert_subset_iff,singleton_subset_iff]
  tauto

variable {H : Design} {x y : Label} {e : Point ↪ Label}
    {a : Index ↪ Block} {b : Fin 7 ↪ Block}

theorem only_size (h : Endpoints H x y) : (onlyRows H x y).card = 7 := by
  have sub : through H {x,y} ⊆ through H {x} := by
    intro t ht
    obtain ⟨ht,sub⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,singleton_subset_iff.mpr (sub (mem_insert_self ..))⟩
  have deg : (through H {x}).card = 13 := h.2.2.1
  rw [onlyRows,card_sdiff_of_subset sub,deg,six_rows h]

theorem enumerate_only (h : Endpoints H x y) :
    ∃ b : Fin 7 ↪ Block, univ.map b = onlyRows H x y :=
  by
    let t : Fin 7 ≃ ↥(onlyRows H x y) :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (only_size h))).symm
    refine ⟨t.toEmbedding.trans (Function.Embedding.subtype _),?_⟩
    ext b
    constructor
    · intro hb
      obtain ⟨r,_,rfl⟩ := mem_map.mp hb
      exact (t r).property
    · intro hb
      refine mem_map.mpr ⟨t.symm ⟨b,hb⟩,mem_univ _,?_⟩
      exact congrArg Subtype.val (t.apply_symm_apply ⟨b,hb⟩)

def sideOf (e : Point ↪ Label) (b : Fin 7 ↪ Block) : Side :=
  fun i => univ.filter fun r => e i ∈ b r

@[simp] theorem side_entry {i : Point} {r : Fin 7} :
    r ∈ sideOf e b i ↔ e i ∈ b r := by simp [sideOf]

theorem side_row (e : Point ↪ Label) (b : Fin 7 ↪ Block) (r : Fin 7) :
    traceRow (sideOf e b) r = restrictRow e (b r) := by
  ext i
  simp [restrictRow]

theorem side_width (h : Endpoints H x y)
    (he : univ.map e = univ \ ({x,y} : Block)) (hb : univ.map b = onlyRows H x y)
    (r : Fin 7) : (traceRow (sideOf e b) r).card = 7 := by
  have mem : b r ∈ onlyRows H x y := hb ▸ mem_map_of_mem b (mem_univ r)
  obtain ⟨hr,bx,by'⟩ := only_mem.mp mem
  have erased : b r \ ({x,y} : Block) = (b r).erase x := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase]
    constructor
    · exact fun hi => ⟨fun eq => hi.2 (.inl eq),hi.1⟩
    · rintro ⟨ne,hi⟩
      exact ⟨hi,fun eq => eq.elim ne (fun e' => by' (e' ▸ hi))⟩
  rw [side_row, ← card_map (f:=e),restrictMap he,erased,
      card_erase_of_mem bx,(h.2.2.2.2.1 _ hr).1]

theorem core_hits (ha : univ.map a = through H {x,y}) (q : Finset Point) :
    hits (core e a) q ↔ ∃ t ∈ through H {x,y}, q.map e ⊆ t := by
  constructor
  · rintro ⟨r,sub⟩
    refine ⟨a r,ha ▸ mem_map_of_mem a (mem_univ r),?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact (core_entry e a j r).mp (in_traceRow.mp (sub hj))
  · rintro ⟨t,ht,sub⟩
    rw [← ha] at ht
    obtain ⟨r,_,rfl⟩ := mem_map.mp ht
    exact ⟨r,fun j hj => in_traceRow.mpr
      ((core_entry e a j r).mpr (sub (mem_map_of_mem e hj)))⟩

theorem side_hits (hb : univ.map b = onlyRows H x y) (q : Finset Point) :
    hits (sideOf e b) q ↔ ∃ t ∈ onlyRows H x y, q.map e ⊆ t := by
  constructor
  · rintro ⟨r,sub⟩
    refine ⟨b r,hb ▸ mem_map_of_mem b (mem_univ r),?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact side_entry.mp (in_traceRow.mp (sub hj))
  · rintro ⟨t,ht,sub⟩
    rw [← hb] at ht
    obtain ⟨r,_,rfl⟩ := mem_map.mp ht
    exact ⟨r,fun _ hj => in_traceRow.mpr (side_entry.mpr (sub (mem_map_of_mem e hj)))⟩

theorem side_extension (h : Endpoints H x y) (he : univ.map e = univ \ ({x,y} : Block))
    (ha : univ.map a = through H {x,y}) (hb : univ.map b = onlyRows H x y) :
    Extension (core e a) (sideOf e b) := by
  refine ⟨side_width h he hb,?_⟩
  intro q hq
  have sz : (insert x (q.map e)).card = 4 := by
    rw [card_insert_of_notMem (avoid he (mem_insert_self ..) _),card_map,hq]
  obtain ⟨t,ht,sub⟩ := h.2.2.2.2.2 _ sz (.inl (mem_insert_self ..))
  obtain ⟨xt,qt⟩ := insert_subset_iff.mp sub
  by_cases yt : y ∈ t
  · exact .inl ((core_hits ha q).mpr ⟨t,mem_filter.mpr ⟨ht,
      insert_subset_iff.mpr ⟨xt,singleton_subset_iff.mpr yt⟩⟩,qt⟩)
  · exact .inr ((side_hits hb q).mpr ⟨t,only_mem.mpr ⟨ht,xt,yt⟩,qt⟩)

theorem swap_endpoints (h : Endpoints H x y) : Endpoints H y x := by
  obtain ⟨xy,sz,dx,dy,rows,cov⟩ := h
  refine ⟨xy.symm,sz,dy,dx,?_,?_⟩
  · intro t ht
    exact ⟨(rows t ht).1,(rows t ht).2.symm⟩
  · exact fun t ht hit => cov t ht hit.symm

/-- Conditions required by the one-sided enumeration. -/
def Admissible (A : Array6) (X : Side) : Prop :=
  Extension A X ∧ (∀ i, 3 ≤ (X i).card) ∧
  ∀ i, (X i).card = 3 → ∀ j, i ≠ j → meetings A X i j = 3

theorem admissible_of_extension {A : Array6} {X : Side} (a : Common A)
    (h : Extension A X) : Admissible A X :=
  ⟨h,extension_degree a h,fun _ tight _ ne => extension_tight a h tight ne⟩

theorem endpoint_side (h : Endpoints H x y) (he : univ.map e = univ \ ({x,y} : Block))
    (ha : univ.map a = through H {x,y}) (hb : univ.map b = onlyRows H x y) :
    Admissible (core e a) (sideOf e b) :=
  admissible_of_extension (core_common h he ha) (side_extension h he ha hb)

def missed (A : Array6) (X Y : Side) : Family :=
  ((univ : Finset Point).powersetCard 4).filter fun q =>
    ¬ hits A q ∧ ¬ hits X q ∧ ¬ hits Y q

theorem missed_eq (h : Endpoints H x y) (ha : univ.map a = through H {x,y})
    (hb : univ.map b = onlyRows H x y) {c : Fin 7 ↪ Block}
    (hc : univ.map c = onlyRows H y x) :
    missed (core e a) (sideOf e b) (sideOf e c) = uncovered H e := by
  ext q
  simp only [missed,uncovered,mem_filter,core_hits ha,side_hits hb,side_hits hc]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨na,nb,nc⟩ t ht sub
    rcases (h.2.2.2.2.1 t ht).2 with xt|yt
    · by_cases yt : y ∈ t
      · exact na ⟨t,mem_filter.mpr ⟨ht,insert_subset_iff.mpr ⟨xt,
          singleton_subset_iff.mpr yt⟩⟩,sub⟩
      · exact nb ⟨t,only_mem.mpr ⟨ht,xt,yt⟩,sub⟩
    · by_cases xt : x ∈ t
      · exact na ⟨t,mem_filter.mpr ⟨ht,insert_subset_iff.mpr ⟨xt,
          singleton_subset_iff.mpr yt⟩⟩,sub⟩
      · exact nc ⟨t,only_mem.mpr ⟨ht,yt,xt⟩,sub⟩
  · intro bad
    refine ⟨?_,?_,?_⟩
    · rintro ⟨t,ht,sub⟩
      exact bad t (mem_filter.mp ht).1 sub
    · rintro ⟨t,ht,sub⟩
      exact bad t (only_mem.mp ht).1 sub
    · rintro ⟨t,ht,sub⟩
      exact bad t (only_mem.mp ht).1 sub

/-- Two sides in a common point order. No completion assumption is used. -/
theorem extract_pair (h : Endpoints H x y) (he : univ.map e = univ \ ({x,y} : Block))
    {k : Fin 7} (key : InClass H x y e k) :
    ∃ X Y : Side, Admissible (rep k) X ∧ Admissible (rep k) Y ∧
      missed (rep k) X Y = uncovered H e := by
  obtain ⟨a,ha,eq⟩ := key
  obtain ⟨b,hb⟩ := enumerate_only h
  obtain ⟨c,hc⟩ := enumerate_only (swap_endpoints h)
  have he' : univ.map e = univ \ ({y,x} : Block) := by rw [pair_comm,he]
  have ha' : univ.map a = through H {y,x} := by rw [pair_comm,ha]
  rw [← eq]
  exact ⟨sideOf e b,sideOf e c,endpoint_side h he ha hb,
    endpoint_side (swap_endpoints h) he' ha' hc,missed_eq h ha hb hc⟩

/-- A sufficient enumeration target on twelve points. Repeated rows
are allowed in this statement, so we use only the forward reduction. -/
def PairDemand (k : Fin 7) : Prop :=
  ∀ X Y : Side, Admissible (rep k) X → Admissible (rep k) Y →
    27 ≤ ∑ i : Point, demand (missed (rep k) X Y) i

theorem class_of_pairs {k : Fin 7} (h : PairDemand k) : ClassDemand k := by
  intro H x y part e he key
  obtain ⟨X,Y,hx,hy,eq⟩ := extract_pair part he key
  rw [← eq]
  exact h X Y hx hy

/-- An alternative target for a test that never evaluates exact demand. -/
def PairBlocked (k : Fin 7) : Prop :=
  ∀ X Y : Side, Admissible (rep k) X → Admissible (rep k) Y →
    ∀ R : Rows, (∀ u, (R u).card = 8) → ¬ covers R (missed (rep k) X Y)

theorem blocked_of_demand {k : Fin 7} (h : PairDemand k) : PairBlocked k := by
  intro X Y hx hy R sz
  exact obstruction _ (h X Y hx hy) R sz

end C1484.Seven
