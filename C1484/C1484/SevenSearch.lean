module
public import C1484.SevenStep

/-!
# Search on column supports

We guess the degree-three set D, put those points first and consider
only the support sizes consistent with D. There are 49 incidences in
the seven rows. Every high point needs at least four. Computing this
budget after each update is a necessary test even when no row is full.
-/
@[expose] public section
open Finset
namespace C1484.Seven

def lowSet (X : Side) : Finset Point := univ.filter fun i => (X i).card = 3

@[simp] theorem mem_lowSet {X : Side} {i : Point} : i ∈ lowSet X ↔ (X i).card = 3 := by
  simp [lowSet]

@[simp] theorem permSide_lowSet (σ : RowRen) (X : Side) :
    lowSet (permSide σ X) = lowSet X := by
  ext i
  simp

theorem side_mass {A : Array6} {X : Side} (h : Extension A X) :
    (∑ i, (X i).card) = 49 := by
  have col (i : Point) : (X i).card = ∑ r : Fin 7, if r ∈ X i then 1 else 0 := by
    rw [← sum_filter,← card_eq_sum_ones]
    congr 1
    ext r
    simp
  simp_rw [col]
  rw [sum_comm]
  have row (r : Fin 7) : (∑ i, if r ∈ X i then 1 else 0) = 7 := by
    rw [← sum_filter,← card_eq_sum_ones]
    exact h.1 r
  simp_rw [row]
  simp

def budget (D P : Finset Point) (X : Side) : ℕ :=
  ∑ i : Point, if i ∈ P then (X i).card else if i ∈ D then 3 else 4

theorem budget_le {D P : Finset Point} {A : Array6} {X Y : Side}
    (h : Admissible A Y) (low : D = lowSet Y) (e : Agrees P X Y) :
    budget D P X ≤ 49 := by
  rw [← side_mass h.1, budget,low]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ P
  · simp [hi,e i hi]
  simp only [ite_eq_right hi,mem_lowSet]
  have := h.2.1 i
  split <;> omega

def allSubsets (n : ℕ) : List (Finset (Fin n)) :=
  (List.finRange n).sublists.map List.toFinset

theorem mem_allSubsets {n : ℕ} (q : Finset (Fin n)) : q ∈ allSubsets n := by
  let l := (List.finRange n).filter fun i => i ∈ q
  have sub : l ∈ (List.finRange n).sublists := List.mem_sublists.mpr List.filter_sublist
  exact List.mem_map.mpr ⟨l,sub,by ext i; simp [l]⟩

def choices (D : Finset Point) (v : Point) : List Column :=
  if v ∈ D then (allSubsets 7).filter fun c => c.card = 3
  else (allSubsets 7).filter fun c => 4 ≤ c.card

theorem mem_choices {D : Finset Point} {A : Array6} {Y : Side}
    (h : Admissible A Y) (low : D = lowSet Y) (v : Point) : Y v ∈ choices D v := by
  rw [choices,low]
  split
  · rename_i hl
    exact List.mem_filter.mpr ⟨mem_allSubsets _,decide_eq_true (mem_lowSet.mp hl)⟩
  · rename_i hl
    rw [mem_lowSet] at hl
    have := h.2.1 v
    exact List.mem_filter.mpr ⟨mem_allSubsets _,decide_eq_true (by omega)⟩

def search (A : Array6) (D : Finset Point) (P : Finset Point) (X : Side) :
    List Point → List Side
  | [] => [X]
  | v :: todo => (choices D v).flatMap fun c =>
    let Y := Function.update X v c
    if budget D (insert v P) Y ≤ 49 ∧ OrderedStep X P c ∧ Advance A P v Y then
      search A D (insert v P) Y todo
    else []

theorem step_mem {A : Array6} {D P : Finset Point} {X Z : Side}
    {v : Point} {todo : List Point} :
    Z ∈ search A D P X (v :: todo) ↔
    ∃ c ∈ choices D v, budget D (insert v P) (Function.update X v c) ≤ 49 ∧
      OrderedStep X P c ∧ Advance A P v (Function.update X v c) ∧
      Z ∈ search A D (insert v P) (Function.update X v c) todo := by
  rw [search,List.mem_flatMap]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  dsimp only
  split
  · rename_i hyp
    exact ⟨fun hx => ⟨hyp.1,hyp.2.1,hyp.2.2,hx⟩,fun h => h.2.2.2⟩
  · rename_i hyp
    exact ⟨fun hx => (List.not_mem_nil hx).elim,
      fun h => (hyp ⟨h.1,h.2.1,h.2.2.1⟩).elim⟩

structure Remaining (P : Finset Point) (todo : List Point) : Prop where
  unique : todo.Nodup
  new : ∀ i ∈ todo, i ∉ P
  all : P ∪ todo.toFinset = univ

variable {A : Array6} {D P : Finset Point} {X Y Z : Side} {v : Point} {todo : List Point}

theorem Remaining.next (h : Remaining P (v :: todo)) : Remaining (insert v P) todo := by
  obtain ⟨out,unique⟩ := List.nodup_cons.mp h.unique
  refine ⟨unique,?_,?_⟩
  · intro i hi hmem
    rcases mem_insert.mp hmem with rfl|hiP
    · exact out hi
    · exact h.new _ (List.mem_cons_of_mem _ hi) hiP
  · simpa only [List.toFinset_cons,union_insert,insert_union] using h.all

theorem search_sound (ca : Common A) (h : PrefixOK A P X) (r : Remaining P todo)
    (m : Z ∈ search A D P X todo) : Admissible A Z := by
  induction todo generalizing P X with
  | nil =>
    have all : P = univ := by simpa using r.all
    have eq : Z = X := by simpa [search] using m
    subst Z P
    exact prefix_finish ca h
  | cons v todo ih =>
    obtain ⟨c,_,_,_,check,m⟩ := step_mem.mp m
    have fresh := r.new v (List.mem_cons_self ..)
    have e : Agrees P X (Function.update X v c) := by
      intro i hi
      exact (Function.update_of_ne (show i ≠ v from fun eq => fresh (eq ▸ hi)) _ _).symm
    exact ih (prefix_step h e check) r.next m

theorem search_complete (ca : Common A) (h : Admissible A Y) (low : D = lowSet Y)
    (e : Agrees P X Y) (r : Remaining P todo) :
    ∃ σ : RowRen, permSide σ Y ∈ search A D P X todo := by
  induction todo generalizing P X Y with
  | nil =>
    have all : P = univ := by simpa using r.all
    have eq : X = Y := funext fun i => e i (by rw [all]; exact mem_univ _)
    exact ⟨Equiv.refl _,by simp [search,eq]⟩
  | cons v todo ih =>
    have fresh := r.new v (List.mem_cons_self ..)
    obtain ⟨σ,fix,ord⟩ := order_step Y P v
    let W := permSide σ Y
    have valid : Admissible A W := (permSide_admissible σ A Y).mpr h
    have lows : D = lowSet W := by simp only [W,permSide_lowSet,low]
    have old : Agrees P X W := fun i hi => (e i hi).trans (fix i hi).symm
    have next := old.insert_update v
    obtain ⟨τ,inside⟩ := ih valid lows next r.next
    refine ⟨σ.trans τ,step_mem.mpr ⟨W v,mem_choices valid lows v,
      budget_le valid lows next,?_,advance_of_agrees ca valid fresh next,?_⟩⟩
    · intro i j lt tie
      exact ord i j lt fun k hk => by rw [← e k hk]; exact tie _ hk
    · rw [← permSide_trans]
      exact inside

end C1484.Seven
