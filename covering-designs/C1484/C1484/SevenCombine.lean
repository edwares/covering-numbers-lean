module
public import C1484.SevenBranches
public import C1484.SevenMulti
public import C1484.SevenBoardHigh
public import C1484.SevenS1L0Landed
public import C1484.SevenS2L0Landed
public import C1484.SevenS2L6Landed
public import C1484.SevenS2L8Landed
public import C1484.SevenS3L0Landed
public import C1484.SevenS3L3Landed
public import C1484.SevenS3L5Landed
public import C1484.SevenS3L6Landed
public import C1484.SevenS3L7Landed
public import C1484.SevenS4L0Landed
public import C1484.SevenS4L3Landed
public import C1484.SevenS4L5Landed
public import C1484.SevenS5L0Landed
public import C1484.SevenS5L3Landed
public import C1484.SevenS6L0Landed
public import C1484.SevenS7L0Landed
public import C1484.SevenS7L2Landed
public import C1484.SevenH1L0Landed
public import C1484.SevenH2L0Landed
public import C1484.SevenH2L6Landed
public import C1484.SevenH2L8Landed
public import C1484.SevenH3L0Landed
public import C1484.SevenH3L3Landed
public import C1484.SevenH3L5Landed
public import C1484.SevenH3L6Landed
public import C1484.SevenH3L7Landed
public import C1484.SevenH4L0Landed
public import C1484.SevenH4L3Landed
public import C1484.SevenH4L5Landed
public import C1484.SevenH5L0Landed
public import C1484.SevenH5L3Landed
public import C1484.SevenH6L0Landed
public import C1484.SevenH7L0Landed
public import C1484.SevenH7L2Landed

/-! Only the 34 one-sided search chains enter as hypotheses here.
Every terminal normalization, all multiple-low exclusions, every orbit
transport and all pair comparisons are already unconditional. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def AtRepresentatives (P : Fin 7 → Point → Prop) (k : Fin 7) := ∀ u ∈ singletons k, P k u

theorem one_from_chains
    (dS1L0 : Contains (rep 0) {0} univ bS1L0d12)
    (dS2L0 : Contains (rep 1) {0} univ bS2L0d12)
    (dS2L6 : Contains (rep 1) {6} univ bS2L6d12)
    (dS2L8 : Contains (rep 1) {8} univ bS2L8d12)
    (dS3L0 : Contains (rep 2) {0} univ bS3L0d12)
    (dS3L3 : Contains (rep 2) {3} univ bS3L3d12)
    (dS3L5 : Contains (rep 2) {5} univ bS3L5d12)
    (dS3L6 : Contains (rep 2) {6} univ bS3L6d12)
    (dS3L7 : Contains (rep 2) {7} univ bS3L7d12)
    (dS4L0 : Contains (rep 3) {0} univ bS4L0d12)
    (dS4L3 : Contains (rep 3) {3} univ bS4L3d12)
    (dS4L5 : Contains (rep 3) {5} univ bS4L5d12)
    (dS5L0 : Contains (rep 4) {0} univ bS5L0d12)
    (dS5L3 : Contains (rep 4) {3} univ bS5L3d12)
    (dS6L0 : Contains (rep 5) {0} univ bS6L0d12)
    (dS7L0 : Contains (rep 6) {0} univ bS7L0d12)
    (dS7L2 : Contains (rep 6) {2} univ bS7L2d12)
    : ∀ k, AtRepresentatives SingletonCase k := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,trivial⟩
  · change ∀ u ∈ [0], SingletonCase 0 u
    simp only [List.forall_mem_cons]
    exact ⟨land landedS1L0 dS1L0,by simp⟩
  · change ∀ u ∈ [0, 6, 8], SingletonCase 1 u
    simp only [List.forall_mem_cons]
    exact ⟨land landedS2L0 dS2L0,
      land landedS2L6 dS2L6,
      land landedS2L8 dS2L8,by simp⟩
  · change ∀ u ∈ [0, 3, 5, 6, 7], SingletonCase 2 u
    simp only [List.forall_mem_cons]
    exact ⟨land landedS3L0 dS3L0,
      land landedS3L3 dS3L3,
      land landedS3L5 dS3L5,
      land landedS3L6 dS3L6,
      land landedS3L7 dS3L7,by simp⟩
  · change ∀ u ∈ [0, 3, 5], SingletonCase 3 u
    simp only [List.forall_mem_cons]
    exact ⟨land landedS4L0 dS4L0,
      land landedS4L3 dS4L3,
      land landedS4L5 dS4L5,by simp⟩
  · change ∀ u ∈ [0, 3], SingletonCase 4 u
    simp only [List.forall_mem_cons]
    exact ⟨land landedS5L0 dS5L0,
      land landedS5L3 dS5L3,by simp⟩
  · change ∀ u ∈ [0], SingletonCase 5 u
    simp only [List.forall_mem_cons]
    exact ⟨land landedS6L0 dS6L0,by simp⟩
  · change ∀ u ∈ [0, 2], SingletonCase 6 u
    simp only [List.forall_mem_cons]
    exact ⟨land landedS7L0 dS7L0,
      land landedS7L2 dS7L2,by simp⟩

theorem high_from_chains
    (dH1L0 : ContainsHigh (rep 0) 0 univ bH1L0d12)
    (dH2L0 : ContainsHigh (rep 1) 0 univ bH2L0d12)
    (dH2L6 : ContainsHigh (rep 1) 6 univ bH2L6d12)
    (dH2L8 : ContainsHigh (rep 1) 8 univ bH2L8d12)
    (dH3L0 : ContainsHigh (rep 2) 0 univ bH3L0d12)
    (dH3L3 : ContainsHigh (rep 2) 3 univ bH3L3d12)
    (dH3L5 : ContainsHigh (rep 2) 5 univ bH3L5d12)
    (dH3L6 : ContainsHigh (rep 2) 6 univ bH3L6d12)
    (dH3L7 : ContainsHigh (rep 2) 7 univ bH3L7d12)
    (dH4L0 : ContainsHigh (rep 3) 0 univ bH4L0d12)
    (dH4L3 : ContainsHigh (rep 3) 3 univ bH4L3d12)
    (dH4L5 : ContainsHigh (rep 3) 5 univ bH4L5d12)
    (dH5L0 : ContainsHigh (rep 4) 0 univ bH5L0d12)
    (dH5L3 : ContainsHigh (rep 4) 3 univ bH5L3d12)
    (dH6L0 : ContainsHigh (rep 5) 0 univ bH6L0d12)
    (dH7L0 : ContainsHigh (rep 6) 0 univ bH7L0d12)
    (dH7L2 : ContainsHigh (rep 6) 2 univ bH7L2d12)
    : ∀ k, AtRepresentatives HighCase k := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,trivial⟩
  · change ∀ u ∈ [0], HighCase 0 u
    simp only [List.forall_mem_cons]
    exact ⟨land_high (u:=0) landedH1L0 dH1L0,by simp⟩
  · change ∀ u ∈ [0, 6, 8], HighCase 1 u
    simp only [List.forall_mem_cons]
    exact ⟨land_high (u:=0) landedH2L0 dH2L0,
      land_high (u:=6) landedH2L6 dH2L6,
      land_high (u:=8) landedH2L8 dH2L8,by simp⟩
  · change ∀ u ∈ [0, 3, 5, 6, 7], HighCase 2 u
    simp only [List.forall_mem_cons]
    exact ⟨land_high (u:=0) landedH3L0 dH3L0,
      land_high (u:=3) landedH3L3 dH3L3,
      land_high (u:=5) landedH3L5 dH3L5,
      land_high (u:=6) landedH3L6 dH3L6,
      land_high (u:=7) landedH3L7 dH3L7,by simp⟩
  · change ∀ u ∈ [0, 3, 5], HighCase 3 u
    simp only [List.forall_mem_cons]
    exact ⟨land_high (u:=0) landedH4L0 dH4L0,
      land_high (u:=3) landedH4L3 dH4L3,
      land_high (u:=5) landedH4L5 dH4L5,by simp⟩
  · change ∀ u ∈ [0, 3], HighCase 4 u
    simp only [List.forall_mem_cons]
    exact ⟨land_high (u:=0) landedH5L0 dH5L0,
      land_high (u:=3) landedH5L3 dH5L3,by simp⟩
  · change ∀ u ∈ [0], HighCase 5 u
    simp only [List.forall_mem_cons]
    exact ⟨land_high (u:=0) landedH6L0 dH6L0,by simp⟩
  · change ∀ u ∈ [0, 2], HighCase 6 u
    simp only [List.forall_mem_cons]
    exact ⟨land_high (u:=0) landedH7L0 dH7L0,
      land_high (u:=2) landedH7L2 dH7L2,by simp⟩

theorem all_blocked
    (one : ∀ k, ∀ u ∈ singletons k, SingletonCase k u)
    (high : ∀ k, ∀ u ∈ singletons k, HighCase k u) :
    ∀ k, PairBlocked k :=
  fun k => blocked_of_branches k (one k) (high k)
    (fun _ ax _ hp hx hy => no_low_pair ax hp hx hy)

end C1484.Seven.Packed
