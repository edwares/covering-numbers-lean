module
public import C1484.SevenMultiDefs

/-! The remaining bit tables after projection onto two low columns. -/
@[expose] public section
open Finset
namespace C1484.Seven.Multi

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def Checked (k : Fin 7) (p : Point × Point) : Prop :=
    ((rep k p.1) ∩ (rep k p.2)).card = 3 ∨ ∃ z, run k p.1 p.2 z = 0

theorem checked_0_0_3 : Checked 0 (0,3) := by
  refine Or.inr ⟨0,?_⟩
  change run 0 0 3 0 = 0
  decide +kernel

theorem checked_1_0_3 : Checked 1 (0,3) := by
  refine Or.inr ⟨0,?_⟩
  change run 1 0 3 0 = 0
  decide +kernel

theorem checked_1_0_6 : Checked 1 (0,6) := by
  refine Or.inr ⟨0,?_⟩
  change run 1 0 6 0 = 0
  decide +kernel

theorem checked_1_0_8 : Checked 1 (0,8) := by
  refine Or.inr ⟨0,?_⟩
  change run 1 0 8 0 = 0
  decide +kernel

theorem checked_1_6_8 : Checked 1 (6,8) := by
  refine Or.inr ⟨0,?_⟩
  change run 1 6 8 0 = 0
  decide +kernel

theorem checked_1_6_10 : Checked 1 (6,10) := by
  refine Or.inr ⟨0,?_⟩
  change run 1 6 10 0 = 0
  decide +kernel

theorem checked_1_8_9 : Checked 1 (8,9) := by
  refine Or.inr ⟨0,?_⟩
  change run 1 8 9 0 = 0
  decide +kernel

theorem checked_2_0_3 : Checked 2 (0,3) := by
  refine Or.inr ⟨0,?_⟩
  change run 2 0 3 0 = 0
  decide +kernel

theorem checked_2_0_5 : Checked 2 (0,5) := by
  refine Or.inr ⟨0,?_⟩
  change run 2 0 5 0 = 0
  decide +kernel

theorem checked_2_0_6 : Checked 2 (0,6) := by
  refine Or.inr ⟨0,?_⟩
  change run 2 0 6 0 = 0
  decide +kernel

theorem checked_2_0_7 : Checked 2 (0,7) := by
  refine Or.inr ⟨0,?_⟩
  change run 2 0 7 0 = 0
  decide +kernel

theorem checked_2_3_5 : Checked 2 (3,5) := by
  refine Or.inr ⟨0,?_⟩
  change run 2 3 5 0 = 0
  decide +kernel

theorem checked_2_3_6 : Checked 2 (3,6) := by
  refine Or.inr ⟨9,?_⟩
  change run 2 3 6 9 = 0
  decide +kernel

theorem checked_2_3_7 : Checked 2 (3,7) := by
  refine Or.inr ⟨0,?_⟩
  change run 2 3 7 0 = 0
  decide +kernel

theorem checked_2_3_8 : Checked 2 (3,8) := by
  refine Or.inr ⟨0,?_⟩
  change run 2 3 8 0 = 0
  decide +kernel

theorem checked_2_3_9 : Checked 2 (3,9) := by
  refine Or.inr ⟨0,?_⟩
  change run 2 3 9 0 = 0
  decide +kernel

theorem checked_2_3_10 : Checked 2 (3,10) := by
  refine Or.inr ⟨0,?_⟩
  change run 2 3 10 0 = 0
  decide +kernel

theorem checked_2_5_6 : Checked 2 (5,6) := by
  refine Or.inr ⟨8,?_⟩
  change run 2 5 6 8 = 0
  decide +kernel

theorem checked_2_5_7 : Checked 2 (5,7) := by
  refine Or.inr ⟨10,?_⟩
  change run 2 5 7 10 = 0
  decide +kernel

theorem checked_2_5_8 : Checked 2 (5,8) := by
  refine Or.inr ⟨3,?_⟩
  change run 2 5 8 3 = 0
  decide +kernel

theorem checked_2_5_9 : Checked 2 (5,9) := by
  refine Or.inr ⟨6,?_⟩
  change run 2 5 9 6 = 0
  decide +kernel

theorem checked_2_6_7 : Checked 2 (6,7) := by
  refine Or.inr ⟨0,?_⟩
  change run 2 6 7 0 = 0
  decide +kernel

theorem checked_2_6_8 : Checked 2 (6,8) := by
  refine Or.inr ⟨0,?_⟩
  change run 2 6 8 0 = 0
  decide +kernel

theorem checked_3_0_3 : Checked 3 (0,3) := by
  refine Or.inr ⟨0,?_⟩
  change run 3 0 3 0 = 0
  decide +kernel

theorem checked_3_0_5 : Checked 3 (0,5) := by
  refine Or.inr ⟨0,?_⟩
  change run 3 0 5 0 = 0
  decide +kernel

theorem checked_3_3_5 : Checked 3 (3,5) := by
  refine Or.inr ⟨0,?_⟩
  change run 3 3 5 0 = 0
  decide +kernel

theorem checked_3_3_6 : Checked 3 (3,6) := by
  refine Or.inr ⟨9,?_⟩
  change run 3 3 6 9 = 0
  decide +kernel

theorem checked_3_3_7 : Checked 3 (3,7) := by
  refine Or.inr ⟨0,?_⟩
  change run 3 3 7 0 = 0
  decide +kernel

theorem checked_3_3_11 : Checked 3 (3,11) := by
  refine Or.inr ⟨0,?_⟩
  change run 3 3 11 0 = 0
  decide +kernel

theorem checked_3_5_6 : Checked 3 (5,6) := by
  refine Or.inr ⟨7,?_⟩
  change run 3 5 6 7 = 0
  decide +kernel

theorem checked_4_0_3 : Checked 4 (0,3) := by
  refine Or.inr ⟨0,?_⟩
  change run 4 0 3 0 = 0
  decide +kernel

theorem checked_4_3_4 : Checked 4 (3,4) := by
  refine Or.inr ⟨0,?_⟩
  change run 4 3 4 0 = 0
  decide +kernel

theorem checked_4_3_6 : Checked 4 (3,6) := by
  refine Or.inr ⟨10,?_⟩
  change run 4 3 6 10 = 0
  decide +kernel

theorem checked_4_3_7 : Checked 4 (3,7) := by
  refine Or.inr ⟨5,?_⟩
  change run 4 3 7 5 = 0
  decide +kernel

theorem checked_5_0_2 : Checked 5 (0,2) := by
  refine Or.inr ⟨4,?_⟩
  change run 5 0 2 4 = 0
  decide +kernel

theorem checked_5_0_4 : Checked 5 (0,4) := by
  refine Or.inr ⟨0,?_⟩
  change run 5 0 4 0 = 0
  decide +kernel

theorem checked_6_0_2 : Checked 6 (0,2) := by
  refine Or.inr ⟨5,?_⟩
  change run 6 0 2 5 = 0
  decide +kernel

theorem checked_6_0_4 : Checked 6 (0,4) := by
  refine Or.inr ⟨0,?_⟩
  change run 6 0 4 0 = 0
  decide +kernel

theorem checked_6_0_6 : Checked 6 (0,6) := by
  refine Or.inr ⟨0,?_⟩
  change run 6 0 6 0 = 0
  decide +kernel

theorem checked_6_0_7 : Checked 6 (0,7) := by
  refine Or.inr ⟨0,?_⟩
  change run 6 0 7 0 = 0
  decide +kernel

theorem checked_6_2_3 : Checked 6 (2,3) := by
  refine Or.inr ⟨4,?_⟩
  change run 6 2 3 4 = 0
  decide +kernel

theorem checked_6_2_4 : Checked 6 (2,4) := by
  refine Or.inr ⟨3,?_⟩
  change run 6 2 4 3 = 0
  decide +kernel

theorem checked_6_2_5 : Checked 6 (2,5) := by
  refine Or.inr ⟨0,?_⟩
  change run 6 2 5 0 = 0
  decide +kernel

theorem checked_6_2_6 : Checked 6 (2,6) := by
  refine Or.inr ⟨10,?_⟩
  change run 6 2 6 10 = 0
  decide +kernel

theorem checked_0 : ∀ p ∈ lowPairs 0, Checked 0 p := by
  change ∀ p ∈ [(0,1),(0,3)], Checked 0 p
  simp only [List.forall_mem_cons]
  exact ⟨Or.inl (by decide +kernel),checked_0_0_3,by simp⟩

theorem checked_1 : ∀ p ∈ lowPairs 1, Checked 1 p := by
  change ∀ p ∈ [(0,1),(0,3),(0,6),(0,8),(6,7),(6,8),(6,10),(8,9)], Checked 1 p
  simp only [List.forall_mem_cons]
  exact ⟨Or.inl (by decide +kernel),checked_1_0_3,checked_1_0_6,checked_1_0_8,Or.inl (by decide +kernel),checked_1_6_8,checked_1_6_10,checked_1_8_9,by simp⟩

theorem checked_2 : ∀ p ∈ lowPairs 2, Checked 2 p := by
  change ∀ p ∈ [(0,1),(0,3),(0,5),(0,6),(0,7),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8)], Checked 2 p
  simp only [List.forall_mem_cons]
  exact ⟨Or.inl (by decide +kernel),checked_2_0_3,checked_2_0_5,checked_2_0_6,checked_2_0_7,Or.inl (by decide +kernel),checked_2_3_5,checked_2_3_6,checked_2_3_7,checked_2_3_8,checked_2_3_9,checked_2_3_10,checked_2_5_6,checked_2_5_7,checked_2_5_8,checked_2_5_9,checked_2_6_7,checked_2_6_8,by simp⟩

theorem checked_3 : ∀ p ∈ lowPairs 3, Checked 3 p := by
  change ∀ p ∈ [(0,1),(0,3),(0,5),(3,4),(3,5),(3,6),(3,7),(3,11),(5,6)], Checked 3 p
  simp only [List.forall_mem_cons]
  exact ⟨Or.inl (by decide +kernel),checked_3_0_3,checked_3_0_5,Or.inl (by decide +kernel),checked_3_3_5,checked_3_3_6,checked_3_3_7,checked_3_3_11,checked_3_5_6,by simp⟩

theorem checked_4 : ∀ p ∈ lowPairs 4, Checked 4 p := by
  change ∀ p ∈ [(0,1),(0,3),(3,4),(3,6),(3,7)], Checked 4 p
  simp only [List.forall_mem_cons]
  exact ⟨Or.inl (by decide +kernel),checked_4_0_3,checked_4_3_4,checked_4_3_6,checked_4_3_7,by simp⟩

theorem checked_5 : ∀ p ∈ lowPairs 5, Checked 5 p := by
  change ∀ p ∈ [(0,1),(0,2),(0,4)], Checked 5 p
  simp only [List.forall_mem_cons]
  exact ⟨Or.inl (by decide +kernel),checked_5_0_2,checked_5_0_4,by simp⟩

theorem checked_6 : ∀ p ∈ lowPairs 6, Checked 6 p := by
  change ∀ p ∈ [(0,1),(0,2),(0,4),(0,6),(0,7),(2,3),(2,4),(2,5),(2,6)], Checked 6 p
  simp only [List.forall_mem_cons]
  exact ⟨Or.inl (by decide +kernel),checked_6_0_2,checked_6_0_4,checked_6_0_6,checked_6_0_7,checked_6_2_3,checked_6_2_4,checked_6_2_5,checked_6_2_6,by simp⟩

theorem checked : ∀ k, ∀ p ∈ lowPairs k, Checked k p := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨checked_0,checked_1,checked_2,checked_3,checked_4,checked_5,checked_6,trivial⟩

end C1484.Seven.Multi
