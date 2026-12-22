module
public import C1484.SevenMultiChecks
public import C1484.SevenMultiMasks

/-!
# No admissible side has two degree-three columns

The two supports have three common-core intersections only when they
are copies. In that case the two side columns are disjoint, and a third
point either has too few side positions or gives a pair already checked
with common intersection two.
-/
@[expose] public section
open Finset C1484.Seven.Packed
namespace C1484.Seven.Multi

theorem check_ne_zero {A : Array6} {X : Side} {x y : Point} {B D : Column}
    (a : Admissible A X) (ne : x ≠ y) (hx : B.card = 3) (hy : D.card = 3)
    (ex : X x = B) (ey : X y = D) (z : Point) : check A x y z B D ≠ 0 := by
  obtain ⟨Y,ay,e1,e2,mem⟩ := anchored_complete a ne hx hy ex ey z
  let F := anchor (domain A x y B D) z B D
  let n := lanes F (List.finRange 12)
  let C := table F (List.finRange 12)
  let V := B ∪ D
  obtain ⟨b,lt,ok⟩ := table_complete (F:=F) (Y:=project Y V) (List.finRange 12) mem
  have s : Position Y C V n b := ⟨lt,fun i => ok i (List.mem_finRange i)⟩
  have sb : Y x ⊆ V := by rw [e1]; exact subset_union_left
  have sd : Y y ⊆ V := by rw [e2]; exact subset_union_right
  let fitting := widthTest C n V &&& protectedMask A C n V x &&& protectedMask A C n V y
  have good : fitting.testBit b = true := by
    simp only [fitting,Nat.testBit_and,width_on ay.1 s,protected_on ay.1 s sb,
      protected_on ay.1 s sd,Bool.and_self]
  have nn : n ≠ 0 := Nat.ne_zero_of_lt lt
  have nf : fitting ≠ 0 := by intro e; simp [e] at good
  change (if n = 0 then 0 else if fitting = 0 then 0 else
    fitting &&& totalTest A C n V) ≠ 0
  rw [ite_eq_right nn,ite_eq_right nf]
  intro eq
  have on := congrArg (fun v : ℕ => v.testBit b) eq
  simp [Nat.testBit_and,good,total_on ay.1 s] at on

theorem checked_ne_three {k : Fin 7} {X : Side} {x y : Point}
    (a : Admissible (rep k) X) (mem : (x,y) ∈ lowPairs k)
    (ne : x ≠ y) (hx : x ∈ lowSet X) (hy : y ∈ lowSet X)
    (small : (rep k x ∩ rep k y).card ≠ 3) : False := by
  obtain ⟨r,u,v⟩ := (representatives k).2.2 x y
  have pos : 0 < (rep k x ∩ rep k y).card := card_pos.mpr ⟨r,mem_inter.mpr ⟨u,v⟩⟩
  obtain ⟨Y,hY,ex,ey⟩ := normalized a ne hx hy pos
  rcases checked k _ mem with e|⟨z,zok⟩
  · exact small e
  · have sz : ∀ d, (second d).card = 3 := by
      intro d
      unfold second
      split
      · decide
      · split <;> decide
    exact check_ne_zero hY ne (by decide : first.card = 3) (sz _) ex ey z zok

theorem pair_distinct : ∀ k, ∀ p ∈ lowPairs k, p.1 ≠ p.2 := by decide +kernel

theorem duplicate_witness : ∀ k, ∀ p ∈ lowPairs k,
    (rep k p.1 ∩ rep k p.2).card = 3 → ∃ z : Point,
    p.1 ≠ z ∧ p.2 ≠ z ∧
    2 ≤ (rep k p.1 ∩ rep k z).card ∧ 2 ≤ (rep k p.2 ∩ rep k z).card ∧
      ((rep k p.1 ∩ rep k z).card = 3 ∨
       ((p.1,z) ∈ lowPairs k ∧ (rep k p.1 ∩ rep k z).card ≠ 3)) := by
  decide +kernel

theorem with_duplicate {k : Fin 7} {X : Side} {x y : Point}
    (a : Admissible (rep k) X) (mem : (x,y) ∈ lowPairs k)
    (ne : x ≠ y) (hx : x ∈ lowSet X) (hy : y ∈ lowSet X)
    (same : (rep k x ∩ rep k y).card = 3) : False := by
  obtain ⟨z,xz,yz,c1,c2,either⟩ := duplicate_witness k (x,y) mem same
  simp only at xz yz c1 c2 either
  have mxy := a.2.2 x (mem_lowSet.mp hx) y ne
  have mxz := a.2.2 x (mem_lowSet.mp hx) z xz
  have myz := a.2.2 y (mem_lowSet.mp hy) z yz
  unfold meetings at mxy mxz myz
  have size := card_union_add_card_inter (X x) (X y)
  rw [mem_lowSet.mp hx,mem_lowSet.mp hy] at size
  have supply : (X z).card ≤ (X x ∩ X z).card + (X y ∩ X z).card +
      (univ \ (X x ∪ X y)).card := by
    have sub : X z ⊆ ((X x ∩ X z) ∪ (X y ∩ X z)) ∪ (univ \ (X x ∪ X y)) := by
      intro r hr
      simp only [mem_union,mem_inter,mem_sdiff,mem_univ,hr,and_true,true_and]
      tauto
    apply (card_le_card sub).trans
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at supply
  have zlow := a.2.1 z
  rcases either with bad|⟨hp,small⟩
  · omega
  · exact checked_ne_three a hp xz hx (mem_lowSet.mpr (by omega)) small

end C1484.Seven.Multi

namespace C1484.Seven

theorem no_low_pair {k : Fin 7} {X : Side} (h : Admissible (rep k) X)
    {p : Point × Point} (hp : p ∈ lowPairs k)
    (hx : p.1 ∈ lowSet X) (hy : p.2 ∈ lowSet X) : False := by
  have ne := Multi.pair_distinct k p hp
  by_cases same : (rep k p.1 ∩ rep k p.2).card = 3
  · exact Multi.with_duplicate h hp ne hx hy same
  · exact Multi.checked_ne_three h hp ne hx hy same

theorem lowSet_card_le_one {k : Fin 7} {X : Side} (h : Admissible (rep k) X) :
    (lowSet X).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  let π := sendLow k x y
  have g : Generated (generators k) π := walk_generated _ _
  have valid := admissible_pull (g.preserves (generators_good k)) h
  have low (u : Point) (hu : u ∈ lowSet X) : π.symm u ∈ lowSet (X ∘ π) := by
    simpa only [mem_lowSet,Function.comp_apply,Equiv.apply_symm_apply] using hu
  rcases pair_routes k x y ne with hp|hp
  · exact no_low_pair valid hp (low x hx) (low y hy)
  · exact no_low_pair valid hp (low y hy) (low x hx)

end C1484.Seven
