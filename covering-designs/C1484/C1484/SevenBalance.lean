module

public import C1484.SevenSupports

/-! The ten weights of any common array satisfy the arithmetic constraints. -/
@[expose] public section
open Finset
namespace C1484.Seven

theorem total_mass {X : Array6} (h : Common X) : mass (weights X) = 12 := by
  have total := by_type h (fun _ => 1)
  have one (k : Fin 10) : freq X (pos k) + freq X (neg k) = (weight X k).natAbs := by
    unfold weight
    rcases exclusive h k with e|e <;> simp [e]
  simp only [Nat.mul_one, one] at total
  rw [← card_eq_sum_ones] at total
  simp only [card_univ,Fintype.card_fin,Fin.sum_univ_succ,Fin.sum_univ_zero] at total
  simp only [mass,weights,Nat.add_assoc,Nat.add_zero] at total ⊢
  exact total

set_option maxHeartbeats 800000 in
theorem balance {X : Array6} (h : Common X) : balanced (weights X) := by
  let P := fun k => freq X (pos k)
  let N := fun k => freq X (neg k)
  have r0 := row_sum h 0
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero] at r0
  change P 0 + (P 1 + (P 2 + (P 3 + (P 4 + (P 5 + (P 6 + (P 7 + (P 8 + (P 9))))))))) = 6 at r0
  have r1 := row_sum h 1
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero] at r1
  change P 0 + (P 1 + (P 2 + (P 3 + (N 4 + (N 5 + (N 6 + (N 7 + (N 8 + (N 9))))))))) = 6 at r1
  have r2 := row_sum h 2
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero] at r2
  change P 0 + (N 1 + (N 2 + (N 3 + (P 4 + (P 5 + (P 6 + (N 7 + (N 8 + (N 9))))))))) = 6 at r2
  have r3 := row_sum h 3
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero] at r3
  change N 0 + (P 1 + (N 2 + (N 3 + (P 4 + (N 5 + (N 6 + (P 7 + (P 8 + (N 9))))))))) = 6 at r3
  have r4 := row_sum h 4
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero] at r4
  change N 0 + (N 1 + (P 2 + (N 3 + (N 4 + (P 5 + (N 6 + (P 7 + (N 8 + (P 9))))))))) = 6 at r4
  have r5 := row_sum h 5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero] at r5
  change N 0 + (N 1 + (N 2 + (P 3 + (N 4 + (N 5 + (P 6 + (N 7 + (P 8 + (P 9))))))))) = 6 at r5
  dsimp only [P,N] at r0 r1 r2 r3 r4 r5
  simp only [balanced, weights, weight]
  omega

end C1484.Seven
