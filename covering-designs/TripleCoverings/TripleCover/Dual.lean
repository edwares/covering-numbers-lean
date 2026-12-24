module

public import TripleCover.Frame

@[expose] public section

/-! An integer row-weight certificate in canonical coordinates.
The weights only use visible positions. The three checked conditions
are nonnegative column weights, nonpositive slope and negative value
on the capacity vector at m = 6. -/

namespace TripleCover.Search
open Finset

def rowSum : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f n + rowSum n f

theorem rowSum_eq {n : ℕ} (hn : n ≤ 13) (f : ℕ → ℤ) :
    rowSum n f = ∑ j : Fin 13 with j.val < n, f j.val := by
  induction n with
  | zero => simp [rowSum]
  | succ n ih =>
    let j : Fin 13 := ⟨n, hn⟩
    have he : (univ.filter fun i : Fin 13 => i.val < n+1) =
        insert j (univ.filter fun i : Fin 13 => i.val < n) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      change i.val < n+1 ↔ i.val = n ∨ i.val < n
      omega
    have hj : j ∉ (univ.filter fun i : Fin 13 => i.val < n) := by simp [j]
    rw [rowSum, he, sum_insert hj, ih (by omega)]

def dualOK (h : ℕ) (D : List ℕ) (w : List ℤ) : Bool :=
  (D.all fun a => decide (0 ≤ rowSum (9+h) (fun i => if a.testBit i then w.getD i 0 else 0))) &&
  decide (rowSum (9+h) (fun i => w.getD i 0) ≤ 0) &&
  decide (rowSum (9+h) (fun i => (7 - (num h i : ℤ)) * w.getD i 0) < 0)

theorem dual {h : ℕ} (D : List ℕ) (w : List ℤ) (ok : dualOK h D w) :
    Excl h (pack D) := by
  intro m B T hm hB hc p F allowed
  have hn : 9+h ≤ 13 := by have := (T.common_range hB).2; omega
  let W : Fin 13 → ℤ := fun i => w.getD (F.f.symm i).val 0
  have hw (i : Fin 13) : w.getD i.val 0 = W (F.f i) := by simp [W]
  have vis (i : Fin 13) :
      i ∈ univ.filter (fun j : Fin 13 => j.val < 9+h) ↔ F.f i ∈ T.visible := by
    simpa only [mem_filter,mem_univ,true_and] using (F.vis i).symm
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨columns, slope⟩, base⟩ := ok
  refine T.separator hm hB (K := T.realized) (fun u hu => mem_image_of_mem _ hu) W ?_ ?_ ?_
  · intro P hP
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hP
    have col := columns (p u) ((pack_spec D _).mp (allowed u hu))
    rw [rowSum_eq hn, ← sum_filter] at col
    refine col.trans_eq (sum_equiv F.f ?_ (fun i _ => hw i))
    intro i
    simp only [mem_filter, mem_univ, true_and, F.col _ hu]
    exact ⟨And.right, fun hi => ⟨(F.vis i).mp (mem_inter.mp hi).1,hi⟩⟩
  · rw [rowSum_eq hn] at slope
    exact (sum_equiv F.f vis (fun i _ => hw i)).symm.trans_le slope
  · rw [rowSum_eq hn] at base
    refine lt_of_eq_of_lt ?_ base
    symm
    refine sum_equiv F.f vis ?_
    intro i hi
    rw [F.cap i (mem_filter.mp hi).2, hw]

end TripleCover.Search
