module
public import C1484.SevenTransport

/-! Finite generating lists, each certified by a corresponding permutation of the core rows. -/
@[expose] public section
namespace C1484.Seven

set_option maxRecDepth 5000
set_option maxHeartbeats 10000000

def mkPerm {n : ℕ} (p q : Fin n → Fin n) (a : ∀ i, q (p i) = i)
    (b : ∀ i, p (q i) = i) : Equiv.Perm (Fin n) :=
  ⟨p,q,a,b⟩

def gen0_0 : Equiv.Perm Point := mkPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] (by decide) (by decide)
theorem gen0_0_good : PreservesCore (rep 0) gen0_0 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen0_1 : Equiv.Perm Point := mkPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11] (by decide) (by decide)
theorem gen0_1_good : PreservesCore (rep 0) gen0_1 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen0_2 : Equiv.Perm Point := mkPerm ![0, 1, 2, 3, 4, 5, 9, 10, 11, 6, 7, 8] ![0, 1, 2, 3, 4, 5, 9, 10, 11, 6, 7, 8] (by decide) (by decide)
theorem gen0_2_good : PreservesCore (rep 0) gen0_2 := by
  refine ⟨mkPerm ![0, 2, 1, 4, 3, 5] ![0, 2, 1, 4, 3, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen0_3 : Equiv.Perm Point := mkPerm ![0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11] ![0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11] (by decide) (by decide)
theorem gen0_3_good : PreservesCore (rep 0) gen0_3 := by
  refine ⟨mkPerm ![1, 0, 2, 3, 5, 4] ![1, 0, 2, 3, 5, 4] (by decide) (by decide), ?_⟩
  decide +kernel

def gen0_4 : Equiv.Perm Point := mkPerm ![3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10, 11] ![3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10, 11] (by decide) (by decide)
theorem gen0_4_good : PreservesCore (rep 0) gen0_4 := by
  refine ⟨mkPerm ![0, 3, 4, 1, 2, 5] ![0, 3, 4, 1, 2, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen1_0 : Equiv.Perm Point := mkPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] (by decide) (by decide)
theorem gen1_0_good : PreservesCore (rep 1) gen1_0 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen1_1 : Equiv.Perm Point := mkPerm ![0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11] ![0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11] (by decide) (by decide)
theorem gen1_1_good : PreservesCore (rep 1) gen1_1 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen1_2 : Equiv.Perm Point := mkPerm ![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11] ![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide)
theorem gen1_2_good : PreservesCore (rep 1) gen1_2 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen1_3 : Equiv.Perm Point := mkPerm ![0, 1, 2, 3, 4, 5, 10, 11, 9, 8, 6, 7] ![0, 1, 2, 3, 4, 5, 10, 11, 9, 8, 6, 7] (by decide) (by decide)
theorem gen1_3_good : PreservesCore (rep 1) gen1_3 := by
  refine ⟨mkPerm ![0, 2, 1, 4, 3, 5] ![0, 2, 1, 4, 3, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen1_4 : Equiv.Perm Point := mkPerm ![3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 10, 11] ![3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 10, 11] (by decide) (by decide)
theorem gen1_4_good : PreservesCore (rep 1) gen1_4 := by
  refine ⟨mkPerm ![0, 3, 4, 1, 2, 5] ![0, 3, 4, 1, 2, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen2_0 : Equiv.Perm Point := mkPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] (by decide) (by decide)
theorem gen2_0_good : PreservesCore (rep 2) gen2_0 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen2_1 : Equiv.Perm Point := mkPerm ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11] ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide)
theorem gen2_1_good : PreservesCore (rep 2) gen2_1 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen2_2 : Equiv.Perm Point := mkPerm ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide)
theorem gen2_2_good : PreservesCore (rep 2) gen2_2 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen2_3 : Equiv.Perm Point := mkPerm ![0, 1, 2, 10, 11, 9, 8, 7, 6, 5, 3, 4] ![0, 1, 2, 10, 11, 9, 8, 7, 6, 5, 3, 4] (by decide) (by decide)
theorem gen2_3_good : PreservesCore (rep 2) gen2_3 := by
  refine ⟨mkPerm ![2, 1, 0, 5, 4, 3] ![2, 1, 0, 5, 4, 3] (by decide) (by decide), ?_⟩
  decide +kernel

def gen3_0 : Equiv.Perm Point := mkPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11] (by decide) (by decide)
theorem gen3_0_good : PreservesCore (rep 3) gen3_0 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen3_1 : Equiv.Perm Point := mkPerm ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11] ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide)
theorem gen3_1_good : PreservesCore (rep 3) gen3_1 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen3_2 : Equiv.Perm Point := mkPerm ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide)
theorem gen3_2_good : PreservesCore (rep 3) gen3_2 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen3_3 : Equiv.Perm Point := mkPerm ![0, 1, 2, 7, 8, 6, 11, 9, 10, 3, 4, 5] ![0, 1, 2, 9, 10, 11, 5, 3, 4, 7, 8, 6] (by decide) (by decide)
theorem gen3_3_good : PreservesCore (rep 3) gen3_3 := by
  refine ⟨mkPerm ![1, 2, 0, 4, 5, 3] ![2, 0, 1, 5, 3, 4] (by decide) (by decide), ?_⟩
  decide +kernel

def gen4_0 : Equiv.Perm Point := mkPerm ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11] ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide)
theorem gen4_0_good : PreservesCore (rep 4) gen4_0 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen4_1 : Equiv.Perm Point := mkPerm ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide)
theorem gen4_1_good : PreservesCore (rep 4) gen4_1 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen4_2 : Equiv.Perm Point := mkPerm ![0, 1, 2, 3, 4, 5, 9, 10, 11, 6, 7, 8] ![0, 1, 2, 3, 4, 5, 9, 10, 11, 6, 7, 8] (by decide) (by decide)
theorem gen4_2_good : PreservesCore (rep 4) gen4_2 := by
  refine ⟨mkPerm ![0, 1, 2, 4, 3, 5] ![0, 1, 2, 4, 3, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen4_3 : Equiv.Perm Point := mkPerm ![0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 11, 10] ![0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 11, 10] (by decide) (by decide)
theorem gen4_3_good : PreservesCore (rep 4) gen4_3 := by
  refine ⟨mkPerm ![0, 2, 1, 3, 4, 5] ![0, 2, 1, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen4_4 : Equiv.Perm Point := mkPerm ![0, 1, 2, 4, 3, 5, 7, 6, 8, 10, 9, 11] ![0, 1, 2, 4, 3, 5, 7, 6, 8, 10, 9, 11] (by decide) (by decide)
theorem gen4_4_good : PreservesCore (rep 4) gen4_4 := by
  refine ⟨mkPerm ![1, 0, 2, 3, 4, 5] ![1, 0, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen4_5 : Equiv.Perm Point := mkPerm ![0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11] ![0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11] (by decide) (by decide)
theorem gen4_5_good : PreservesCore (rep 4) gen4_5 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 5, 4] ![0, 1, 2, 3, 5, 4] (by decide) (by decide), ?_⟩
  decide +kernel

def gen5_0 : Equiv.Perm Point := mkPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] (by decide) (by decide)
theorem gen5_0_good : PreservesCore (rep 5) gen5_0 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen5_1 : Equiv.Perm Point := mkPerm ![0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9] ![0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9] (by decide) (by decide)
theorem gen5_1_good : PreservesCore (rep 5) gen5_1 := by
  refine ⟨mkPerm ![1, 0, 2, 3, 4, 5] ![1, 0, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen5_2 : Equiv.Perm Point := mkPerm ![4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3] ![8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7] (by decide) (by decide)
theorem gen5_2_good : PreservesCore (rep 5) gen5_2 := by
  refine ⟨mkPerm ![4, 5, 0, 1, 2, 3] ![2, 3, 4, 5, 0, 1] (by decide) (by decide), ?_⟩
  decide +kernel

def gen6_0 : Equiv.Perm Point := mkPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] (by decide) (by decide)
theorem gen6_0_good : PreservesCore (rep 6) gen6_0 := by
  refine ⟨mkPerm ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen6_1 : Equiv.Perm Point := mkPerm ![0, 1, 3, 2, 5, 4, 9, 10, 11, 6, 7, 8] ![0, 1, 3, 2, 5, 4, 9, 10, 11, 6, 7, 8] (by decide) (by decide)
theorem gen6_1_good : PreservesCore (rep 6) gen6_1 := by
  refine ⟨mkPerm ![0, 2, 1, 4, 3, 5] ![0, 2, 1, 4, 3, 5] (by decide) (by decide), ?_⟩
  decide +kernel

def gen6_2 : Equiv.Perm Point := mkPerm ![7, 8, 6, 5, 9, 3, 2, 0, 1, 4, 10, 11] ![7, 8, 6, 5, 9, 3, 2, 0, 1, 4, 10, 11] (by decide) (by decide)
theorem gen6_2_good : PreservesCore (rep 6) gen6_2 := by
  refine ⟨mkPerm ![3, 5, 2, 0, 4, 1] ![3, 5, 2, 0, 4, 1] (by decide) (by decide), ?_⟩
  decide +kernel

def generators : Fin 7 → List (Equiv.Perm Point) := ![
  [gen0_0, gen0_1, gen0_2, gen0_3, gen0_4],
  [gen1_0, gen1_1, gen1_2, gen1_3, gen1_4],
  [gen2_0, gen2_1, gen2_2, gen2_3],
  [gen3_0, gen3_1, gen3_2, gen3_3],
  [gen4_0, gen4_1, gen4_2, gen4_3, gen4_4, gen4_5],
  [gen5_0, gen5_1, gen5_2],
  [gen6_0, gen6_1, gen6_2]]

theorem generators_good (k : Fin 7) : ∀ g ∈ generators k, PreservesCore (rep k) g := by
  revert k
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,trivial⟩
  · change ∀ g ∈ [gen0_0, gen0_1, gen0_2, gen0_3, gen0_4], PreservesCore (rep 0) g
    simp only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨gen0_0_good,gen0_1_good,gen0_2_good,gen0_3_good,gen0_4_good,by simp⟩
  · change ∀ g ∈ [gen1_0, gen1_1, gen1_2, gen1_3, gen1_4], PreservesCore (rep 1) g
    simp only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨gen1_0_good,gen1_1_good,gen1_2_good,gen1_3_good,gen1_4_good,by simp⟩
  · change ∀ g ∈ [gen2_0, gen2_1, gen2_2, gen2_3], PreservesCore (rep 2) g
    simp only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨gen2_0_good,gen2_1_good,gen2_2_good,gen2_3_good,by simp⟩
  · change ∀ g ∈ [gen3_0, gen3_1, gen3_2, gen3_3], PreservesCore (rep 3) g
    simp only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨gen3_0_good,gen3_1_good,gen3_2_good,gen3_3_good,by simp⟩
  · change ∀ g ∈ [gen4_0, gen4_1, gen4_2, gen4_3, gen4_4, gen4_5], PreservesCore (rep 4) g
    simp only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨gen4_0_good,gen4_1_good,gen4_2_good,gen4_3_good,gen4_4_good,gen4_5_good,by simp⟩
  · change ∀ g ∈ [gen5_0, gen5_1, gen5_2], PreservesCore (rep 5) g
    simp only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨gen5_0_good,gen5_1_good,gen5_2_good,by simp⟩
  · change ∀ g ∈ [gen6_0, gen6_1, gen6_2], PreservesCore (rep 6) g
    simp only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨gen6_0_good,gen6_1_good,gen6_2_good,by simp⟩

end C1484.Seven
