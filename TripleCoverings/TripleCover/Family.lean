module
public import TripleCover.Dag1_5
public import TripleCover.Dag2_4
public import TripleCover.Seed
public import TripleCover.Exact

@[expose] public section

/-!
# Triple coverings of a set of size 2k−1

The statements below do not require any certificate assumptions.
Both root exclusions quantify over all m ≥ 6. The proof uses the finite
branch certificates in the imported modules directly.
-/

namespace TripleCover
open Finset Search

theorem no_one {m : ℕ} (hm : 6 ≤ m) : NoCase m 1 :=
  noCase_of_root (Or.inl rfl) seed1 root1 test1 hm

theorem no_two {m : ℕ} (hm : 6 ≤ m) : NoCase m 2 :=
  noCase_of_root (Or.inr rfl) seed2 root2 test2 hm

/-- At most two points lie in exactly six rows. The row indices are
distinct, but rows with equal contents are allowed. -/
theorem at_most_two_low {m : ℕ} (hm : 6 ≤ m) : FewLow m :=
  fewLow_of_cases hm (no_one hm) (no_two hm)

/-- The minimum size of an ordinary family of k-sets covering every triple
of a (2k−1)-set is thirteen for k = 7, 8, 9 and fourteen for k ≥ 10. -/
theorem exact_family (k : ℕ) (hk : 7 ≤ k) :
    ExactValue (2*k-1) k (if k ≤ 9 then 13 else 14) := by
  obtain _ | m := k
  · omega
  have hm : 6 ≤ m := by omega
  rw [show 2*(m+1)-1 = 2*m+1 by omega,
      show (if m+1 ≤ 9 then 13 else 14 : ℕ) = (if m ≤ 8 then 13 else 14) by
        split <;> split <;> omega]
  exact exact_of_rows (upper hm) (lower hm (at_most_two_low hm))

theorem fourteen (k : ℕ) (hk : 10 ≤ k) : ExactValue (2*k-1) k 14 := by
  simpa only [ite_eq_right (show ¬ k ≤ 9 by omega)] using exact_family k (by omega)

/-- Restatement with just sets, cardinalities and containment. -/
theorem covering_triples (k : ℕ) (hk : 7 ≤ k) :
    (∀ B : Finset (Finset (Fin (2*k-1))), (∀ b ∈ B, b.card = k) →
       (∀ T : Finset (Fin (2*k-1)), T.card = 3 → ∃ b ∈ B, T ⊆ b) →
       (if k ≤ 9 then 13 else 14) ≤ B.card) ∧
    (∃ B : Finset (Finset (Fin (2*k-1))), (∀ b ∈ B, b.card = k) ∧
       (∀ T : Finset (Fin (2*k-1)), T.card = 3 → ∃ b ∈ B, T ⊆ b) ∧
       B.card = (if k ≤ 9 then 13 else 14)) := by
  obtain ⟨hl,B,hB,hc⟩ := exact_family k hk
  exact ⟨fun F a b => hl F ⟨a,b⟩, B, hB.1, hB.2, hc⟩

theorem c13_7_3 : ExactValue 13 7 13 := exact_family 7 (by decide)
theorem c15_8_3 : ExactValue 15 8 13 := exact_family 8 (by decide)
theorem c17_9_3 : ExactValue 17 9 13 := exact_family 9 (by decide)
theorem c19_10_3 : ExactValue 19 10 14 := fourteen 10 (by decide)
theorem c21_11_3 : ExactValue 21 11 14 := fourteen 11 (by decide)
theorem c23_12_3 : ExactValue 23 12 14 := fourteen 12 (by decide)
theorem c25_13_3 : ExactValue 25 13 14 := fourteen 13 (by decide)
theorem c27_14_3 : ExactValue 27 14 14 := fourteen 14 (by decide)

end TripleCover
