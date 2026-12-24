module
public import LeapsInBounds.Proofs.CoveringDesignTen.Bridge
public import LeapsInBounds.Proofs.CoveringDesignTen.Kernel

/-!
# Ruling out sixteen blocks for C(10,5,3)

Fix a point x and a partner in three of its eight blocks. The marked
pair splits the blocks into 3 common, 5 through x alone, 5 through the
partner alone and 3 through neither. The decision tree enumerates each
five-block part by covering the pairs missed by the common blocks.

First relabel the entire link through x to one of 17 representatives,
allowing the partner to change. The second five-block part can then be
any of the 1,302 labeled completions. The bit-column check rules out
covering the residual triples by three further blocks.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignTen
open Finset LeapsInBounds.CoveringDesign CoveringDesignCounts CoveringDesignLift

private theorem sort3 {S : Finset Nat} (sz : S.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ S = {a,b,c} := by
  have pos : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' pos
  have ha := S.min'_mem pos
  obtain ⟨b,c,ne,eq⟩ := card_eq_two.mp (show (S.erase a).card = 2 by rw [card_erase_of_mem ha,sz])
  have lt (i) (hi : i ∈ S.erase a) : a < i :=
    lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hi).2) (mem_erase.mp hi).1.symm
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨a,b,c,lt _ (by simp [eq]),h,(insert_erase ha).symm.trans (congrArg (insert a) eq)⟩
  · exact ⟨a,c,b,lt _ (by simp [eq]),h,
      (insert_erase ha).symm.trans (congrArg (insert a) (eq.trans (pair_comm _ _)))⟩

theorem lower_10_5_3 : LowerBound 10 5 3 17 := by
  intro B hc
  by_contra! small
  have h := regular hc small
  let x : V := 0
  obtain ⟨f,r,w,firstLink⟩ := normal h x
  obtain ⟨p,hp,secondLink⟩ := sideRows h w (f 8) x (.inr ⟨rfl,rfl⟩)
  obtain ⟨S,sz,lim,lastLink⟩ := lastRows h w
  obtain ⟨a,b,c,hab,hbc,eq⟩ := sort3 sz
  have hc' := lim c (by simp [eq])
  have nr : number r < 17 := Nat.mod_lt _ (by decide)
  let u := get seeds (number r)
  have hu : u ∈ seeds := get_mem (by rw [show seeds.length = 17 by decide]; exact nr)
  have hv : demand p ∈ candidates := by rw [← table_ok]; exact List.mem_map_of_mem hp
  have z := no_match hu hv
  have startBit : On (2^27720-1) (a + pairs b + triples c) := by
    rw [On,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact rank3 hab hbc hc'
  have keepBit : On (screen compact (u &&& demand p) (2^27720-1)) (a + pairs b + triples c) := by
    refine screen_on startBit ?_
    intro j hj hm
    rw [On,Nat.testBit_and,Bool.and_eq_true] at hm
    have len : j < columns.length := by simpa only [compact,List.length_map] using hj
    have lj : j < 56 := by rwa [show columns.length = 56 by decide] at len
    obtain ⟨init,miss⟩ := seed_ok ⟨_,nr⟩ ⟨_,lj⟩ hm.1
    obtain ⟨sub,card,fix⟩ := tri_ok ⟨_,lj⟩ init
    change tri j ⊆ outside at sub
    obtain ⟨d,hd,hs⟩ := hc.2 ((tri j).image f) (by rw [card_image_of_injective _ w.inj]; exact card)
    have contained : tri j ⊆ proj f d := fun i hi =>
      proj_mem.mpr (hs (mem_image_of_mem f hi))
    have rest : tri j ⊆ traceRow f d :=
      fun i hi => mem_erase.mpr ⟨(mem_erase.mp (sub hi)).1,contained hi⟩
    have nx : x ∉ d := by
      intro dx
      obtain ⟨v,hv,ev⟩ := firstLink d (mem_rows.mpr ⟨hd,dx⟩)
      rw [ev] at contained
      rcases List.mem_append.mp hv with hv|hv
      · exact fix _ hv contained
      · exact miss _ hv contained
    have ny : f 8 ∉ d := by
      intro dy
      obtain ⟨i,hi,ei⟩ := secondLink d (mem_rows.mpr ⟨hd,dy⟩) nx
      rw [ei] at rest
      exact quad_ok ⟨_,lj⟩ ⟨_,below i hi⟩ (from_demand hm.2 hi) rest
    obtain ⟨i,hi,ei⟩ := lastLink d hd nx ny
    rw [ei] at rest
    have bit : On (get columns j) i := large_ok ⟨_,lj⟩ ⟨_,lim _ hi⟩ rest
    rw [show get compact j = group (get columns j) 56 by simp [get,compact,len]]
    apply group_on hab hbc hc'
    rw [eq,mem_insert,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact .inl bit
    · exact .inr (.inl bit)
    · exact .inr (.inr bit)
  rw [z] at keepBit
  simp [On] at keepBit

theorem lower_11_6_4 : LowerBound 11 6 4 32 := pointDeletion lower_10_5_3
theorem lower_12_7_5 : LowerBound 12 7 5 55 := pointDeletion lower_11_6_4
theorem lower_13_8_6 : LowerBound 13 8 6 90 := pointDeletion lower_12_7_5

end LeapsInBounds.Proofs.CoveringDesignTen
