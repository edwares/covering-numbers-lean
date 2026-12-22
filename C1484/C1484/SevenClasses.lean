module

public import C1484.SevenMoves

/-!
Explicit representatives in the same order and point labeling as the
supplement. Codes 0 through 6 correspond to paper classes 1 through 7.
-/
@[expose] public section
open Finset
namespace C1484.Seven

def rep : Fin 7 → Array6 := ![
  ![{0,1,2},{0,1,2},{0,1,2},{0,3,4},{0,3,4},{0,3,4},
    {1,3,5},{1,3,5},{1,3,5},{2,4,5},{2,4,5},{2,4,5}],
  ![{0,1,2},{0,1,2},{0,1,2},{0,3,4},{0,3,4},{0,3,4},
    {1,3,5},{1,3,5},{2,3,5},{1,4,5},{2,4,5},{2,4,5}],
  ![{0,1,2},{0,1,2},{0,1,2},{0,3,4},{0,3,4},{1,3,4},
    {0,3,5},{1,3,5},{2,3,5},{1,4,5},{2,4,5},{2,4,5}],
  ![{0,1,2},{0,1,2},{0,1,2},{0,3,4},{0,3,4},{1,3,4},
    {0,3,5},{2,3,5},{2,3,5},{1,4,5},{1,4,5},{2,4,5}],
  ![{0,1,2},{0,1,2},{0,1,2},{0,3,4},{1,3,4},{2,3,4},
    {0,3,5},{1,3,5},{2,3,5},{0,4,5},{1,4,5},{2,4,5}],
  ![{0,1,2},{0,1,2},{0,1,3},{0,1,3},{2,3,4},{2,3,4},
    {2,3,5},{2,3,5},{0,4,5},{0,4,5},{1,4,5},{1,4,5}],
  ![{0,1,2},{0,1,2},{0,1,3},{0,2,4},{1,3,4},{2,3,4},
    {0,3,5},{2,3,5},{2,3,5},{0,4,5},{1,4,5},{1,4,5}]]

/-- Transport the published arrays into the order chosen by the linear objective. -/
def align : Fin 7 → Ren := ![
  perm ![0,1,3,5,2,4] ![0,1,4,2,5,3] (by decide) (by decide),
  perm ![1,2,5,4,0,3] ![4,0,1,5,3,2] (by decide) (by decide),
  perm ![3,4,5,1,0,2] ![4,3,5,0,1,2] (by decide) (by decide),
  perm ![3,4,5,1,0,2] ![4,3,5,0,1,2] (by decide) (by decide),
  perm ![3,4,5,0,1,2] ![3,4,5,0,1,2] (by decide) (by decide),
  perm ![0,2,3,4,1,5] ![0,4,1,2,3,5] (by decide) (by decide),
  perm ![0,1,4,3,2,5] ![0,1,4,3,2,5] (by decide) (by decide)]

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem representatives : ∀ k, Common (rep k) := by decide +kernel

theorem aligned : ∀ k, weights (move (align k) (rep k)) = target k := by decide +kernel

def fourth : Fin 7 → ℕ := ![324,196,118,132,90,96,54]

theorem moment_rep : ∀ k, moment (rep k) = fourth k := by decide +kernel

theorem distinguish {i j : Fin 7} (eq : moment (rep i) = moment (rep j)) : i = j := by
  rw [moment_rep,moment_rep] at eq
  exact (by decide : ∀ u v, fourth u = fourth v → u = v) i j eq

theorem inequivalent {i j : Fin 7} (h : Iso (rep i) (rep j)) : i = j :=
  distinguish (moment_iso h)

/-- Every admissible common array has one and only one class.
The witnessing pair of permutations need not be unique. -/
theorem classification {X : Array6} (h : Common X) : ∃! k : Fin 7, Iso X (rep k) := by
  obtain ⟨p,k,hk⟩ := reaches_target h
  have iso := iso_of_moves h (representatives k) p (align k) (hk.trans (aligned k).symm)
  refine ⟨k,iso,fun j hj => ?_⟩
  exact distinguish ((moment_iso hj).symm.trans (moment_iso iso))

end C1484.Seven
