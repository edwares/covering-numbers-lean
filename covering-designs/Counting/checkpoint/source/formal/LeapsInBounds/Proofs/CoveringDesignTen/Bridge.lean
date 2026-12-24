module
public import LeapsInBounds.Proofs.CoveringDesignTen.Frame
public import LeapsInBounds.Proofs.CoveringDesignTen.Lookup

/-! Projecting the two point links and the three remaining blocks. -/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignTen
open Finset LeapsInBounds.CoveringDesign CoveringDesignCounts

variable {B : Family} {x : V} {f : P → V}
def traceRow (f : P → V) (a : Finset V) := (proj f a).erase 8

theorem Frame.recover (w : Frame B x f) (a : Finset V) :
    (proj f a).image f = a.erase x := by
  have all : univ.image f = univ.erase x := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ w.inj]; simp)
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨w.avoid j,mem_univ _⟩
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨w.avoid i,proj_mem.mp hi⟩
  · intro h
    obtain ⟨ne,hj⟩ := mem_erase.mp h
    have hj' : j ∈ univ.image f := by rw [all]; simp [ne]
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj'
    exact mem_image_of_mem _ (proj_mem.mpr hj)

theorem Frame.project (w : Frame B x f) (a : Finset V) :
    (traceRow f a).image f = (a.erase x).erase (f 8) := by
  rw [← w.recover]
  ext j
  simp only [traceRow,mem_image,mem_erase]
  constructor
  · rintro ⟨i,⟨ne,hi⟩,rfl⟩
    exact ⟨fun h => ne (w.inj h),i,hi,rfl⟩
  · rintro ⟨ne,i,hi,rfl⟩
    exact ⟨i,⟨fun h => ne (congrArg f h),hi⟩,rfl⟩

theorem Frame.three (w : Frame B x f) (h : Regular B) : mult B x (f 8) = 3 := by
  refine le_antisymm ?_ (pairs_three (p := 3) h.cov (by decide) x _ (w.avoid 8))
  let T := (fixed.map pts).toFinset
  have small : T.card ≤ 3 := by decide +kernel
  refine le_trans (card_le_card_of_injOn (proj f) ?_ ?_) small
  · intro a ha
    obtain ⟨z,hz,e⟩ := w.shared a ha
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,e.symm⟩)
  · intro a ha b hb eq
    have same := congrArg (image f) eq
    rw [w.recover,w.recover] at same
    exact (insert_erase (mem_rows.mp (mem_rows.mp ha).1).2).symm.trans
      ((congrArg (insert x) same).trans (insert_erase (mem_rows.mp (mem_rows.mp hb).1).2))

def Side (x : V) (f : P → V) (p q : V) :=
  (p = x ∧ q = f 8) ∨ (p = f 8 ∧ q = x)

private theorem classifyRows (D : Family) (n k : Nat) (lookup : Nat → Finset P)
    (table : ∀ a ∈ outside.powersetCard k, ∃ i : Fin n, lookup i.val = a)
    (size : ∀ a ∈ D, (traceRow f a).card = k)
    (inj : Set.InjOn (traceRow f) ↑D) :
    ∃ S : Finset Nat, S.card = D.card ∧ (∀ i ∈ S, i < n) ∧
        ∀ a ∈ D, ∃ i ∈ S, traceRow f a = lookup i := by
  classical
  have exists_idx (a) (ha : a ∈ D) : ∃ i : Nat, i < n ∧ traceRow f a = lookup i := by
    have sub : traceRow f a ⊆ outside := erase_subset_erase _ (subset_univ _)
    obtain ⟨i,hi⟩ := table _ (mem_powersetCard.mpr ⟨sub,size a ha⟩)
    exact ⟨_,i.isLt,hi.symm⟩
  let idx := fun a => if h : a ∈ D then (exists_idx a h).choose else 0
  have good (a) (ha : a ∈ D) : idx a < n ∧ traceRow f a = lookup (idx a) := by
    simpa only [idx,dite_eq_left ha] using (exists_idx a ha).choose_spec
  refine ⟨D.image idx,card_image_of_injOn ?_,?_,fun a ha => ⟨_,mem_image_of_mem idx ha,(good a ha).2⟩⟩
  · intro a ha b hb eq
    exact inj ha hb ((good a ha).2.trans ((congrArg lookup eq).trans (good b hb).2.symm))
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (good _ ha).1

theorem sideRows (h : Regular B) (w : Frame B x f) (p q : V) (hp : Side x f p q) :
    ∃ r ∈ records, ∀ a ∈ rows B p, q ∉ a → ∃ i ∈ unpack r, traceRow f a = quad i := by
  let D := rows B p \ rows B q
  have inter : rows B p ∩ rows B q = rows (rows B x) (f 8) := by
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ext <;> simp <;> tauto
  have sd : D.card = 5 := by
    have t := card_sdiff_add_card_inter (rows B p) (rows B q)
    rw [inter] at t
    change D.card + mult B x (f 8) = deg B p at t
    rw [w.three h,h.eight] at t
    omega
  have off (a) (ha : a ∈ D) : p ∈ a ∧ q ∉ a := by
    obtain ⟨u,v⟩ := mem_sdiff.mp ha
    exact ⟨(mem_rows.mp u).2,fun hh => v (mem_rows.mpr ⟨(mem_rows.mp u).1,hh⟩)⟩
  have eq (a) (ha : a ∈ D) : (traceRow f a).image f = a.erase p := by
    rw [w.project]
    have := (off _ ha).2
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact erase_eq_of_notMem (fun hm => this (mem_erase.mp hm).2)
    · rw [erase_eq_of_notMem this]
  obtain ⟨S,sz,lim,idx⟩ := classifyRows (f := f) D 70 4 quad all_quad (by
    intro a ha
    rw [← card_image_of_injective _ w.inj,eq _ ha,card_erase_of_mem (off _ ha).1,
        h.cov.1 _ (mem_rows.mp (mem_sdiff.mp ha).1).1]) (by
    intro a ha b hb e
    have g := congrArg (image f) e
    rw [eq _ ha,eq _ hb] at g
    exact (insert_erase (off a ha).1).symm.trans
      ((congrArg (insert p) g).trans (insert_erase (off b hb).1)))
  have cov (j) (hj : j < 19) : ∃ i ∈ S, On (get single j) i := by
    obtain ⟨sub,card,miss⟩ := edge_ok ⟨j,hj⟩
    change edge j ⊆ outside at sub
    have np : p ∉ (edge j).image f := by
      intro he
      obtain ⟨i,hi,he⟩ := mem_image.mp he
      rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact w.avoid i he
      · exact (mem_erase.mp (sub hi)).1 (w.inj he)
    obtain ⟨a,ha,ss⟩ := h.cov.2 (insert p ((edge j).image f)) (by
      rw [card_insert_of_notMem np,card_image_of_injective _ w.inj,show (edge j).card = 2 from card])
    have ap := ss (mem_insert_self _ _)
    have s : edge j ⊆ proj f a := fun i hi =>
      proj_mem.mpr (ss (mem_insert_of_mem (mem_image_of_mem _ hi)))
    have aq : q ∉ a := by
      intro aq
      have ad : a ∈ rows (rows B x) (f 8) := by
        rw [← inter]; exact mem_inter.mpr ⟨mem_rows.mpr ⟨ha,ap⟩,mem_rows.mpr ⟨ha,aq⟩⟩
      obtain ⟨z,hz,eq'⟩ := w.shared a ad
      rw [eq'] at s
      exact miss z hz s
    obtain ⟨i,hi,he⟩ := idx a (mem_sdiff.mpr ⟨mem_rows.mpr ⟨ha,ap⟩,fun hv => aq (mem_rows.mp hv).2⟩)
    refine ⟨i,hi,pair_ok ⟨_,hj⟩ ⟨_,lim _ hi⟩ ?_⟩
    change edge j ⊆ quad i
    rw [← he]
    exact fun z hz => mem_erase.mpr ⟨(mem_erase.mp (sub hz)).1,s hz⟩
  obtain ⟨r,hr,er⟩ := classified S (sz.trans sd) lim cov
  refine ⟨r,hr,?_⟩
  intro a ha aq
  obtain ⟨i,hi,he⟩ := idx a (mem_sdiff.mpr ⟨ha,fun hv => aq (mem_rows.mp hv).2⟩)
  exact ⟨i,List.mem_toFinset.mp (er.symm ▸ hi),he⟩

theorem normal (h : Regular B) (x : V) :
    ∃ (g : P → V) (r : Nat), Frame B x g ∧
      ∀ a ∈ rows B x, ∃ z ∈ shape r, proj g a = pts z := by
  obtain ⟨f,w⟩ := initial_frame h x
  obtain ⟨r,hr,side⟩ := sideRows h w x (f 8) (.inl ⟨rfl,rfl⟩)
  obtain ⟨e,he⟩ := relabel hr
  let g := f ∘ e.symm
  have all (a) (ha : a ∈ rows B x) : ∃ z ∈ shape r, proj g a = pts z := by
    obtain ⟨z,hz,eq⟩ : ∃ z ∈ layout r, proj f a = pts z := by
      by_cases p : f 8 ∈ a
      · obtain ⟨z,hz,eq⟩ := w.shared a (mem_rows.mpr ⟨ha,p⟩)
        exact ⟨z,List.mem_append_left _ hz,eq⟩
      obtain ⟨i,hi,eq⟩ := side a ha p
      rw [traceRow,erase_eq_of_notMem (mt proj_mem.mp p)] at eq
      exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,rfl⟩),eq⟩
    obtain ⟨b,hb,hj⟩ := he _ hz
    refine ⟨_,hb,?_⟩
    ext i
    have hi := hj (e.symm i)
    rw [← eq,e.apply_symm_apply] at hi
    rw [proj_mem] at hi ⊢; exact hi
  refine ⟨g,r,⟨w.inj.comp e.symm.injective,fun i => w.avoid _,?_⟩,all⟩
  intro a ha
  obtain ⟨z,hz,eq⟩ := all a (mem_rows.mp ha).1
  refine ⟨z,?_,eq⟩
  rcases List.mem_append.mp hz with hz|hz
  · exact hz
  have lt : number r < 17 := Nat.mod_lt _ (by decide)
  exact False.elim (standard_ok ⟨_,lt⟩ _ hz (eq ▸ (proj_mem.mpr (mem_rows.mp ha).2 : (8 : P) ∈ proj g a)))

theorem lastRows (h : Regular B) (w : Frame B x f) :
    ∃ S : Finset Nat, S.card = 3 ∧ (∀ i ∈ S, i < 56) ∧
      ∀ a ∈ B, x ∉ a → f 8 ∉ a → ∃ i ∈ S, traceRow f a = large i := by
  let D := B \ (rows B x ∪ rows B (f 8))
  have sd : D.card = 3 := by
    have hu := card_union_add_card_inter (rows B x) (rows B (f 8))
    rw [show rows B x ∩ rows B (f 8) = rows (rows B x) (f 8) by ext; simp; tauto] at hu
    change _ + mult B x (f 8) = deg B x + deg B (f 8) at hu
    rw [w.three h,h.eight,h.eight] at hu
    unfold D
    rw [card_sdiff_of_subset (show rows B x ∪ rows B (f 8) ⊆ B from union_subset (filter_subset _ _) (filter_subset _ _)),h.size]
    omega
  have back (a) (ha : a ∈ D) : (traceRow f a).image f = a := by
    obtain ⟨ha,no⟩ := mem_sdiff.mp ha
    rw [w.project,erase_eq_of_notMem (show x ∉ a from fun hm =>
      no (mem_union_left _ (mem_rows.mpr ⟨ha,hm⟩))),
      erase_eq_of_notMem (show f 8 ∉ a from fun hm => no (mem_union_right _ (mem_rows.mpr ⟨ha,hm⟩)))]
  obtain ⟨S,sz,lim,idx⟩ := classifyRows (f := f) D 56 5 large all_large (by
    intro a ha
    rw [← card_image_of_injective _ w.inj,back _ ha,h.cov.1 _ (mem_sdiff.mp ha).1]) (by
    intro a ha b hb e
    exact (back _ ha).symm.trans ((congrArg (image f) e).trans (back _ hb)))
  refine ⟨S,sz.trans sd,lim,?_⟩
  intro a ha hx hy
  exact idx a (by simp [D,ha,hx,hy])

end LeapsInBounds.Proofs.CoveringDesignTen
