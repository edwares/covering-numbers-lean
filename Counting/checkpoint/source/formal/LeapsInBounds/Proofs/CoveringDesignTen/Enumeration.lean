module
public import LeapsInBounds.Proofs.CoveringDesignTen.Search

/-! Completeness of the five-block decision tree. -/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignTen
open Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem has_flag {α : Type} {f : α → Nat} {l : List α} {i : Nat}
    (h : On (flags f l) i) : ∃ a ∈ l, f a = i := by
  induction l with
  | nil => simp [flags,On] at h
  | cons a l ih =>
    simp only [flags,On,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with h|h
    · exact ⟨a,by simp,h⟩
    obtain ⟨z,hz,eq⟩ := ih h
    exact ⟨z,List.mem_cons_of_mem _ hz,eq⟩

theorem move_ok : ∀ j : Fin 19, ∀ i : Fin 70,
    On (get single j.val) i.val → keep j.val i.val = both (cut j.val i.val) := by decide +kernel

theorem missing_ok : ∀ j : Fin 19, ∀ i : Fin 70,
    On (get missing i.val) j.val → ¬ On (get single j.val) i.val := by decide +kernel

structure State (S : Finset Nat) (m u v : Nat) : Prop where
  lim : ∀ i ∈ S, i < 70
  cover : ∀ j, On m j → j < 19 ∧ ∃ i ∈ S, On (get single j) i
  alive : ∀ i ∈ S, On u i
  free : ∀ i ∈ S, ∀ j ∈ S, i < j → On v (70*i+j)

theorem advance {α : Type} {f : Nat → Nat → Nat → Nat → α → Bool}
    {S : Finset Nat} {m u v w : Nat} {l : Layer α} (st : State S m u v)
    (h : node f m u v w l = true) :
    ∃ i ∈ S, ∃ b, (i,b) ∈ l ∧
      State (S.erase i) (m &&& get missing i) (u &&& cut m.log2 i) (v &&& keep m.log2 i) ∧
      f (m &&& get missing i) (u &&& cut m.log2 i) (v &&& keep m.log2 i) (70*w+i) b = true := by
  simp only [node,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true] at h
  let e := m.log2
  obtain ⟨he,z,hz,pos⟩ := st.cover e (Nat.testBit_log2 h.1.1)
  let T := S.filter (fun j => On (get single e) j)
  have ht : T.Nonempty := ⟨z, mem_filter.mpr ⟨hz,pos⟩⟩
  let i := T.min' ht
  obtain ⟨hi,hp⟩ := mem_filter.mp (T.min'_mem ht)
  have live : On (flags Prod.fst l) i := by
    rw [← h.1.2]
    exact (Nat.testBit_and _ _ _).trans (Bool.and_eq_true_iff.mpr ⟨hp,st.alive _ hi⟩)
  obtain ⟨⟨a,b⟩,hb,ha⟩ := has_flag live
  change a = i at ha
  subst a
  have good (j) (hj : j ∈ S.erase i) : On (cut e i) j := by
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    have no : ¬(On (get single e) j ∧ j < i+1) := by
      rintro ⟨p,k⟩
      have : i ≤ j := min'_le _ _ (mem_filter.mpr ⟨hj,p⟩)
      omega
    rw [On,cut,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
        Nat.testBit_two_pow_sub_one,decide_eq_true (st.lim _ hj)]
    by_cases hh : j < i+1
    · have hn : (get single e).testBit j = false := Bool.eq_false_iff.mpr (fun p => no ⟨p,hh⟩)
      simp [hn]
    · simp [hh]
  refine ⟨i,hi,b,hb,⟨fun j hj => st.lim _ (mem_erase.mp hj).2,?_,?_,?_⟩,h.2 _ hb⟩
  · intro j h
    simp only [On,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨hj,k,hk,hkp⟩ := st.cover _ h.1
    exact ⟨hj,k,mem_erase.mpr ⟨by
      rintro rfl
      exact missing_ok ⟨_,hj⟩ ⟨_,st.lim _ hi⟩ h.2 hkp,hk⟩,hkp⟩
  · intro j hj
    rw [On,Nat.testBit_and]
    exact Bool.and_eq_true_iff.mpr ⟨st.alive _ (mem_erase.mp hj).2,good j hj⟩
  · intro j hj k hk lt
    have kj := st.lim _ (mem_erase.mp hj).2
    have kk := st.lim _ (mem_erase.mp hk).2
    have eq : keep m.log2 i = both (cut e i) := move_ok ⟨_,he⟩ ⟨_,st.lim _ hi⟩ hp
    rw [eq,On,Nat.testBit_and]
    refine Bool.and_eq_true_iff.mpr ⟨st.free _ (mem_erase.mp hj).2 _ (mem_erase.mp hk).2 lt,?_⟩
    rw [both,Nat.testBit_and,show 70*j+k=k+j*70 by omega]
    exact Bool.and_eq_true_iff.mpr ⟨rep_on (good k hk) kj,spread_on (good j hj) kk kj⟩

theorem finish {S : Finset Nat} {m u v w : Nat} {l : Leaf}
    (st : State S m u v) (h : last m u v w l = true) (hs : S.card = 2) :
    ∃ r ∈ l, first r*4900+second r*70+third r = w ∧ S = {fourth r, fifth r} := by
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp hs
  obtain ⟨a,b,lt,eq⟩ : ∃ a b, a < b ∧ S = {a,b} := by
    rcases lt_or_gt_of_ne ne with hh|hh
    · exact ⟨i,j,hh,eq⟩
    · exact ⟨j,i,hh,eq.trans (pair_comm _ _)⟩
  have ha : a ∈ S := by simp [eq]
  have hb : b ∈ S := by simp [eq]
  have la := st.lim _ ha
  have lb := st.lim _ hb
  have ok : On (screen pairTests m v) (70*a+b) := by
    apply screen_on (st.free a ha b hb lt)
    intro k hk hp
    have eq' : get pairTests k = either (get single k) := by
      simp only [pairTests,List.length_map] at hk
      simp [get,pairTests,hk]
    rw [eq',either,On,Nat.testBit_or,show 70*a+b=b+a*70 by omega]
    obtain ⟨_,z,hz,hy⟩ := st.cover _ hp
    rw [eq,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact Bool.or_eq_true_iff.mpr (.inr (spread_on hy lb la))
    · exact Bool.or_eq_true_iff.mpr (.inl (rep_on hy la))
  simp only [last,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  rw [On,← h.1,Nat.testBit_and,Bool.and_eq_true] at ok
  obtain ⟨r,hr,he⟩ := has_flag ok.2
  refine ⟨r,hr,h.2 r hr,?_⟩
  have h1 : fourth r = a := by unfold fourth; omega
  have h2 : fifth r = b := by unfold fifth; omega
  rwa [h1,h2]

theorem ordered_ok : ∀ i j : Fin 70, i.val < j.val → On ordered (70*i.val+j.val) := by decide +kernel

theorem classified (S : Finset Nat) (sz : S.card = 5)
    (lim : ∀ i ∈ S, i < 70) (cov : ∀ j, j < 19 → ∃ i ∈ S, On (get single j) i) :
    ∃ r ∈ records, (unpack r).toFinset = S := by
  have st : State S 524287 (2^70-1) ordered := by
    refine ⟨lim,?_,?_,fun i hi j hj lt => ordered_ok ⟨_,lim _ hi⟩ ⟨_,lim _ hj⟩ lt⟩
    · intro j h
      change On (2^19-1) j at h
      rw [On,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h
      exact ⟨h,cov j h⟩
    · intro i hi
      rw [On,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact lim _ hi
  obtain ⟨a,ha,t,ht,sa,h1⟩ := advance st checked
  obtain ⟨b,hb,p,hp,sb,h2⟩ := advance sa h1
  obtain ⟨c,hc,l,hl,sc,h3⟩ := advance sb h2
  obtain ⟨r,hr,he,eq⟩ := finish sc h3 (by
    rw [card_erase_of_mem hc,card_erase_of_mem hb,card_erase_of_mem ha,sz])
  have aa := lim _ ha
  have bb := sa.lim _ hb
  have cc := sb.lim _ hc
  have ra : first r = a := by unfold first second third at *; omega
  have rb : second r = b := by unfold first second third at *; omega
  have rc : third r = c := by unfold first second third at *; omega
  refine ⟨r,?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨_,ht,List.mem_flatMap.mpr ⟨_,hp,List.mem_flatMap.mpr ⟨_,hl,hr⟩⟩⟩
  · simp only [unpack,List.toFinset_cons,List.toFinset_nil,ra,rb,rc]
    rw [show insert (fourth r) (insert (fifth r) ∅) = ((S.erase a).erase b).erase c from eq.symm,
      insert_erase hc,insert_erase hb,insert_erase ha]

end LeapsInBounds.Proofs.CoveringDesignTen
