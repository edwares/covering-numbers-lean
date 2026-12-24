module

public import TripleCover.TwoCore

@[expose] public section

/-! Linear residual-demand certificates, one per surviving clique.
Every implication uses the row sizes and m ≥ 6 only. -/

namespace TripleCover.Two
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

def survivors : List (List ℕ) :=
  [[121, 181, 206, 227, 252, 345, 405, 1641, 1701, 1842, 1865, 1925],
   [121, 182, 227, 252, 569, 946, 970, 1078, 1842, 1866, 1925],
   [121, 182, 227, 252, 569, 946, 1078, 1393, 1841, 1842, 1866, 1925],
   [121, 182, 451, 476, 569, 946, 1078, 1393, 1642, 1701, 1841, 1842],
   [121, 227, 252, 345, 569, 793, 946, 970, 1842, 1866, 1925, 2017],
   [121, 227, 252, 345, 569, 793, 946, 1393, 1841, 1842, 1866, 1925, 2017],
   [121, 227, 252, 345, 569, 793, 1393, 1641, 1841, 1842, 1865, 1866, 1925, 2017],
   [227, 252, 945, 970, 1842, 1865, 1925, 1926, 2017, 2018],
   [227, 252, 945, 1394, 1841, 1842, 1865, 1926, 2017, 2018],
   [227, 252, 945, 1701, 1841, 1842, 1865, 1925, 1926, 2017, 2018],
   [227, 252, 1841, 1842, 1865, 1866, 1925, 1926, 2017, 2018]]

local macro "checkDemand" : tactic => `(tactic| (
  intro m n hm eqs
  have e0 := eqs 0 (by decide)
  have e1 := eqs 1 (by decide)
  have e2 := eqs 2 (by decide)
  have e3 := eqs 3 (by decide)
  have e4 := eqs 4 (by decide)
  have e5 := eqs 5 (by decide)
  have e6 := eqs 6 (by decide)
  have e7 := eqs 7 (by decide)
  have e8 := eqs 8 (by decide)
  have e9 := eqs 9 (by decide)
  have e10 := eqs 10 (by decide)
  unfold Demand
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  simp [weight, Nat.testBit, conflict] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 ⊢
  repeat' apply And.intro
  all_goals omega))

theorem cert0 : Certificate [121, 181, 206, 227, 252, 345, 405, 1641, 1701, 1842, 1865, 1925] := by
  refine ⟨by decide, [[206], [1842]],
    [121, 181, 206, 227, 252, 345, 405, 1641, 1701, 1842, 1865, 1925],
    [121, 181, 252, 1865, 1925], ?_⟩
  checkDemand

theorem cert1 : Certificate [121, 182, 227, 252, 569, 946, 970, 1078, 1842, 1866, 1925] := by
  refine ⟨by decide, [[121], [1866]],
    [121, 182, 227, 252, 569, 946, 970, 1078, 1842, 1866, 1925],
    [182, 946, 1078, 1842, 1925], ?_⟩
  checkDemand

theorem cert2 : Certificate [121, 182, 227, 252, 569, 946, 1078, 1393, 1841, 1842, 1866, 1925] := by
  refine ⟨by decide, [[227], [252], [1866], [1925]],
    [121, 182, 227, 252, 569, 946, 1078, 1393, 1841, 1842, 1866, 1925],
    [121, 182, 569, 1078, 1841, 1842, 1866, 1925], ?_⟩
  checkDemand

theorem cert3 : Certificate [121, 182, 451, 476, 569, 946, 1078, 1393, 1642, 1701, 1841, 1842] := by
  refine ⟨by decide, [[476], [1642], [1701]],
    [121, 182, 451, 476, 569, 946, 1078, 1393, 1642, 1701, 1841, 1842],
    [1642, 1701, 1841, 1842], ?_⟩
  checkDemand

theorem cert4 : Certificate [121, 227, 252, 345, 569, 793, 946, 970, 1842, 1866, 1925, 2017] := by
  refine ⟨by decide, [[121], [1842], [1866]],
    [121, 227, 252, 345, 569, 793, 946, 970, 1842, 1866, 1925],
    [946, 970, 1842, 1866, 1925], ?_⟩
  checkDemand

theorem cert5 : Certificate [121, 227, 252, 345, 569, 793, 946, 1393, 1841, 1842, 1866, 1925, 2017] := by
  refine ⟨by decide, [[252], [1842], [1866]],
    [121, 227, 252, 345, 569, 793, 946, 1393, 1841, 1842, 1866, 1925],
    [1841, 1842, 1866, 1925], ?_⟩
  checkDemand

theorem cert6 : Certificate [121, 227, 252, 345, 569, 793, 1393, 1641, 1841, 1842, 1865, 1866, 1925, 2017] := by
  refine ⟨by decide, [[252], [1842], [1866]],
    [121, 227, 252, 345, 569, 793, 1393, 1641, 1841, 1842, 1865, 1866, 1925],
    [1841, 1842, 1865, 1866, 1925], ?_⟩
  checkDemand

theorem cert7 : Certificate [227, 252, 945, 970, 1842, 1865, 1925, 1926, 2017, 2018] := by
  refine ⟨by decide, [[252], [1842], [1865]],
    [227, 252, 945, 970, 1842, 1865, 1925, 1926],
    [1842, 1865, 1925, 1926], ?_⟩
  checkDemand

theorem cert8 : Certificate [227, 252, 945, 1394, 1841, 1842, 1865, 1926, 2017, 2018] := by
  refine ⟨by decide, [[252], [1841], [1865]],
    [227, 252, 945, 1394, 1841, 1842, 1865, 1926],
    [1841, 1842, 1865, 1926], ?_⟩
  checkDemand

theorem cert9 : Certificate [227, 252, 945, 1701, 1841, 1842, 1865, 1925, 1926, 2017, 2018] := by
  refine ⟨by decide, [[252], [1842], [1865]],
    [227, 252, 945, 1701, 1841, 1842, 1865, 1925, 1926],
    [1841, 1842, 1865, 1925, 1926], ?_⟩
  checkDemand

theorem cert10 : Certificate [227, 252, 1841, 1842, 1865, 1866, 1925, 1926, 2017, 2018] := by
  refine ⟨by decide, [[252], [1841, 1842], [1865, 1866]],
    [252, 1841, 1842, 1865, 1866, 1925, 1926],
    [1841, 1842, 1865, 1866, 1925, 1926], ?_⟩
  checkDemand

theorem valid {K : List ℕ} (hk : K ∈ survivors) : Certificate K := by
  simp only [survivors, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10

theorem impossible {m : ℕ} {B : Rows m 13} (T : Marks B) (hm : 6 ≤ m)
    (hB : IsCover B) (hc : T.common.card = 2) (p : Pt m → ℕ) (K : List ℕ)
    (hK : K ∈ survivors) (hp : ∀ u ∈ T.outside, p u ∈ K)
    (mass : ∀ i : ℕ, i < 11 → (T.outside.filter fun u => (p u).testBit i).card +
      (if i < 2 then 3 else if i < 5 then 2 else 1) = m + 1)
    (meet : ∀ u ∈ T.outside, ∀ v ∈ T.outside, ∀ w ∈ T.outside, ∀ i ∈ T.visible,
      u ∈ B i → v ∈ B i → w ∈ B i → p u &&& p v &&& p w ≠ 0) : False :=
  impossible_of hm hB hc (valid hK) hp mass meet

end TripleCover.Two
