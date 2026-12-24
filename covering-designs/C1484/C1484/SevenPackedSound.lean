module

public import C1484.SevenPackedSets

/-! A passed batch implies the original threshold of 27 for every indexed pair. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

variable {A : Array6} {X Y : Side} {T : Test} {b : ℕ}

private theorem two_lists (b : ℕ) (f g : Point → ℕ) :
    value b (count (((List.finRange 12).map f) ++ ((List.finRange 12).map g))) ≤
      ∑ j : Point, (bit b (f j) + bit b (g j)) := by
  apply (count_le b _).trans
  rw [List.map_append, List.sum_append, List.map_map, List.map_map,
      ← List.sum_toFinset _ (List.nodup_finRange 12),
      ← List.sum_toFinset (bit b ∘ g) (List.nodup_finRange 12),
      List.toFinset_finRange,sum_add_distrib]
  exact le_rfl

theorem score_bound (h : Lane A X Y T b) (i : Point) :
    2 * bit b (ge8 (score T i)) + bit b (ge15 (score T i)) ≤
      demand (missed A X Y) i := by
  apply (point_round b _).trans
  unfold demand
  apply Nat.div_le_div_right
  apply Nat.add_le_add_right
  unfold score
  apply (two_lists b _ _).trans
  refine sum_le_sum fun j _ => (pair_round b _).trans ?_
  exact Nat.div_le_div_right (Nat.add_le_add_right (pc_bound h i j) _)

theorem result_bound (h : Lane A X Y T b) (on : (result T).testBit b = true) :
    27 ≤ ∑ i, demand (missed A X Y) i := by
  obtain ⟨lows, highs⟩ := and_at.mp on
  have low (i : Point) : bit b (ge8 (score T i)) = 1 :=
    Bool.toNat_eq_one.mpr (lows _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
  have high : 3 ≤ ∑ i : Point, bit b (ge15 (score T i)) := by
    let f := fun i => ge15 (score T i)
    let c := count ((List.finRange 12).map f)
    have pos : bit b (ge3 c) = 1 := Bool.toNat_eq_one.mpr highs
    have big := (bits b c).2.1
    rw [pos,Nat.mul_one] at big
    exact big.trans (count_points b f)
  have all := Finset.sum_le_sum (s := univ) (fun i _ => score_bound h i)
  simp only [low, Nat.mul_one, sum_add_distrib, sum_const, card_fin,
    smul_eq_mul] at all
  omega

theorem chunk {B : Data} {a m x y : ℕ}
    (passed : check A B a m = true) (hx : x < m) (hy : y < B.n) :
    27 ≤ ∑ i, demand (missed A (read B.L (a+x)) (read B.D y)) i := by
  have h := lane (a:=a) A hx hy
  apply result_bound h
  rw [beq_iff_eq.mp passed]
  exact h.active

def Verified (A : Array6) (B : Data) : Prop :=
  ∀ x < B.m, ∀ y < B.n, 27 ≤ ∑ i, demand (missed A (read B.L x) (read B.D y)) i

theorem verify_chunks {B : Data} {n m : ℕ} (size : B.m = m*n)
    (checks : ∀ r : Fin m, check A B (r.val*n) n = true) : Verified A B := by
  intro x hx y hy
  rw [size] at hx
  have hn : 0 < n := by
    by_contra! bad
    have : n = 0 := by omega
    simp [this] at hx
  have lt : x / n < m := (Nat.div_lt_iff_lt_mul hn).mpr hx
  have h := chunk (checks ⟨x / n,lt⟩) (Nat.mod_lt x hn) hy
  rw [show (⟨x / n,lt⟩ : Fin m).val * n + x % n = x by
    change x / n * n + x % n = x
    rw [Nat.mul_comm, Nat.div_add_mod]] at h
  exact h

private theorem hit_eq {X X' : Side} {σ : Equiv.Perm (Fin 7)}
    (p : ∀ i, X' i = (X i).map σ.toEmbedding) (q : Finset Point) :
    hits X' q ↔ hits X q := by
  constructor
  · rintro ⟨r,sub⟩
    refine ⟨σ.symm r,fun i hi => in_traceRow.mpr ?_⟩
    have ht := in_traceRow.mp (sub hi)
    rw [p] at ht
    exact mem_map_equiv.mp ht
  · rintro ⟨r,sub⟩
    refine ⟨σ r,fun i hi => in_traceRow.mpr ?_⟩
    rw [p]
    exact mem_map_of_mem σ.toEmbedding (in_traceRow.mp (sub hi))

theorem lookup_demand {B : Data} (ok : Verified A B)
    (x : Objects B.L B.m X) (y : Objects B.D B.n Y) :
    27 ≤ ∑ i, demand (missed A X Y) i := by
  obtain ⟨s,hs,σ,hx⟩ := x
  obtain ⟨t,ht,τ,hy⟩ := y
  have eq : missed A (read B.L s) (read B.D t) = missed A X Y := by
    ext q
    simp only [missed,mem_filter,hit_eq hx,hit_eq hy]
  rw [← eq]
  exact ok s hs t ht

theorem lookup {B : Data} (ok : Verified A B) :
    ∀ X Y, Objects B.L B.m X → Objects B.D B.n Y →
    ∀ R : Rows, (∀ u, (R u).card = 8) → ¬ covers R (missed A X Y) :=
  fun _ _ x y => obstruction _ (lookup_demand ok x y)

end C1484.Seven.Packed
