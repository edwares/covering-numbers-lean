module
public import LeapsInBounds.Proofs.QuadLinks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Counting for the seven-position certificate. An indexed family retains
    coincident supports. The global graph inequality works at any order. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadTrace
open Finset LeapsInBounds.CoveringDesign QuadLower QuadLinks

variable {ι α : Type} [DecidableEq α]

structure Balanced (S : Finset ι) (R : Finset α) (A : ι → Finset α) : Prop where
  rows : R.card = 14
  inside (x) : x ∈ S → A x ⊆ R
  len (x) : x ∈ S → (A x).card = 7
  even (r) : r ∈ R → 2 * (S.filter (fun i => r ∈ A i)).card = S.card
  pair (x y) : x ∈ S → y ∈ S → 3 ≤ (A x ∩ A y).card
  triple (x y z) : x ∈ S → y ∈ S → z ∈ S → (A x ∩ A y ∩ A z).Nonempty

theorem atLow {v k : ℕ} {B : Finset (Finset (Fin v))} {x : Fin v}
    (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B) (hx : x ∈ low B) :
    Balanced (univ.erase x) (col B x) (link B x) := by
  refine ⟨len hx,fun _ _ => inter_subset_left,fun _ hy =>
    seven hv hk hB hx (mem_erase.mp hy).1,?_,?_,?_⟩
  · intro a ha
    rw [balance hB ha,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  · intro y z _ _
    have e : link B x y ∩ link B x z = col B x ∩ col B y ∩ col B z := by
      ext; simp only [link,mem_inter]; grind
    rw [e]; exact meet3 hv hk hB x y z
  exact fun _ _ _ _ _ _ => linkTriple (by omega) hB _ _ _ _

variable {S : Finset ι} {R : Finset α} {A : ι → Finset α} {x y : ι}

def group (S : Finset ι) (A : ι → Finset α) (x : ι) (T : Finset α) :=
  S.filter (fun y => A x ∩ A y = T)

def holders (S : Finset ι) (A : ι → Finset α) (T : Finset α) :=
  S.filter (fun z => T ⊆ A z)

/-- Neighbourhoods of the endpoints of an edge on a fixed triple are disjoint.
    Otherwise three seven-sets each intersect pairwise in exactly T and occupy
    7 + 4 + 4 rows. -/
theorem neighbours (b : Balanced S R A) (hx : x ∈ S) (hy : y ∈ S)
    (edge : (A x ∩ A y).card = 3) :
    (group S A x (A x ∩ A y)).card + (group S A y (A x ∩ A y)).card ≤
      (holders S A (A x ∩ A y)).card := by
  classical
  have dis : Disjoint (group S A x (A x ∩ A y)) (group S A y (A x ∩ A y)) := by
    apply disjoint_left.mpr
    intro z h g
    obtain ⟨hz,ex⟩ := mem_filter.mp h
    have ey := (mem_filter.mp g).2
    have e : (A x ∪ A y) ∩ A z = A x ∩ A y := by
      rw [union_inter_distrib_right,ex,ey,union_self]
    have l := card_le_card (union_subset
      (union_subset (b.inside x hx) (b.inside y hy)) (b.inside z hz))
    have t := card_union_add_card_inter (A x) (A y)
    have u := card_union_add_card_inter (A x ∪ A y) (A z)
    rw [e,edge,b.len z hz] at u
    rw [b.rows] at l
    rw [edge,b.len x hx,b.len y hy] at t
    omega
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with h|h <;> obtain ⟨hz,e⟩ := mem_filter.mp h <;>
    exact mem_filter.mpr ⟨hz,e.symm.subset.trans inter_subset_right⟩

/-- The multiplier may be any nonnegative function of the triple. The intended
    choice divides a common multiple by the number of holders. -/
def score (S : Finset ι) (A : ι → Finset α) (f : Finset α → ℕ) (x y : ι) : ℤ :=
  let T := A x ∩ A y
  if T.card = 3 then (f T : ℤ) * (2 * (group S A x T).card - ((holders S A T).card:ℤ))
  else 0

theorem edges (b : Balanced S R A) (f : Finset α → ℕ) :
    (∑ x ∈ S, ∑ y ∈ S, score S A f x y) ≤ 0 := by
  have h (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      score S A f x y + score S A f y x ≤ 0 := by
    unfold score
    rw [inter_comm (A y) (A x)]
    dsimp only
    split
    · rename_i edge
      have := neighbours b hx hy edge
      rw [← mul_add]
      exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    simp
  have p := sum_le_sum (fun x hx => sum_le_sum (h x hx))
  simp only [sum_add_distrib,sum_const_zero] at p
  have swap : (∑ x ∈ S, ∑ y ∈ S, score S A f y x) =
      ∑ x ∈ S, ∑ y ∈ S, score S A f x y := sum_comm
  rw [swap] at p
  omega

theorem equality (b : Balanced S R A) (f : Finset α → ℕ)
    (localBound : ∀ x ∈ S, 0 ≤ ∑ y ∈ S, score S A f x y) :
    ∀ x ∈ S, ∑ y ∈ S, score S A f x y = 0 := by
  have a := sum_le_sum localBound
  rw [sum_const_zero] at a
  have e := le_antisymm (edges b f) a
  intro x hx
  by_contra bad
  have d : (0:ℤ) < ∑ y ∈ S, score S A f x y :=
    lt_of_le_of_ne (localBound x hx) (Ne.symm bad)
  classical
  have step (z) (hz : z ∈ S) :
      (if z = x then (1:ℤ) else 0) ≤ ∑ y ∈ S, score S A f z y := by
    split
    · subst z; omega
    exact localBound z hz
  have s := sum_le_sum step
  rw [sum_ite_eq',ite_eq_left hx,e] at s
  omega

def multiplicity (S : Finset ι) (A : ι → Finset α) (x : ι) :=
  (S.filter (fun z => A z = A x)).card

def load (S : Finset ι) (A : ι → Finset α) (r : α) :=
  (S.filter (fun i => r ∈ A i)).card

theorem count (S : Finset ι) (A : ι → Finset α) (T : Finset α) :
    ∑ i ∈ S, (T ∩ A i).card = ∑ r ∈ T, load S A r := by
  have e (i) : T ∩ A i = T.filter (· ∈ A i) := by ext; simp
  simp only [e, load, card_filter]
  rw [sum_comm]

theorem budget (b : Balanced S R A) (hx : x ∈ S) :
    2 * ∑ z ∈ S, ((A x ∩ A z).card - 3) = S.card := by
  have a := sum_congr (s₁ := S) rfl (fun z hz => Nat.sub_add_cancel (b.pair x z hx hz))
  rw [sum_add_distrib,sum_const,smul_eq_mul,count] at a
  have e := sum_const_nat (s := A x) (fun r hr => b.even r (b.inside x hx hr))
  change (∑ r ∈ A x, 2*load S A r) = _ at e
  rw [← mul_sum,b.len x hx] at e
  omega

theorem maxMass (b : Balanced S R A) (hx : x ∈ S) : 8 * multiplicity S A x ≤ S.card := by
  have h (z) (_ : z ∈ S) : 4*(if A z = A x then 1 else 0) ≤ (A x ∩ A z).card - 3 := by
    split
    · rename_i e; rw [e,inter_self,b.len x hx]
    simp
  have a := sum_le_sum h
  rw [← mul_sum,← card_filter] at a
  have t := budget b hx
  unfold multiplicity
  omega

theorem outsideSq (L : Finset α) (G : Finset ι) (P : ι → Finset α)
    (nl : L.card = 7) (inc : ∀ z ∈ G, P z ⊆ L) (len : ∀ z ∈ G, (P z).card = 3) :
    9*G.card*G.card ≤ 7*(∑ y ∈ G, ∑ z ∈ G, (P y ∩ P z).card) := by
  have aux (y) (hy : y ∈ G) : ∑ z ∈ G, (P y ∩ P z).card =
      ∑ r ∈ L, if r ∈ P y then load G P r else 0 := by
    rw [count,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (inc y hy)]
  rw [sum_congr rfl aux,sum_comm]
  have load2 (r) (_ : r ∈ L) :
      (∑ y ∈ G, if r ∈ P y then load G P r else 0) = load G P r * load G P r := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    rfl
  rw [sum_congr rfl load2]
  have t := count G P L
  have l (y) (hy : y ∈ G) : (L ∩ P y).card = 3 := by rw [inter_eq_right.mpr (inc y hy),len y hy]
  rw [sum_const_nat l] at t
  have sq (a c : ℕ) : 42*c*a ≤ 49*(a*a)+9*(c*c) := by
    have q (x y : ℕ) (h : x ≤ y) : 2*x*y ≤ x*x+y*y := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      have t : 2*x*(x+d)+d*d = x*x+(x+d)*(x+d) := by grind
      omega
    rcases Nat.le_total (7*a) (3*c) with h|h
    · convert q _ _ h using 1 <;> grind
    · convert q _ _ h using 1 <;> grind
  have q := sum_le_sum (s := L) (fun r _ => sq (load G P r) G.card)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← t,sum_const,smul_eq_mul,nl] at q
  grind

/-- A four-set trace may contain multiple distinct supports. Its total
    multiplicity is bounded using their outside triples, with no assumption
    about the multiplicities within the group. -/
theorem fourTrace (b : Balanced S R A) (hx : x ∈ S) (T : Finset α) (nt : T.card = 4) :
    32 * (group S A x T).card + 14 * multiplicity S A x ≤ 7*S.card := by
  let G := group S A x T
  let L := R \ A x
  let P (z : ι) := A z \ A x
  have ng (z) (hz : z ∈ G) : z ∈ S ∧ A x ∩ A z = T := mem_filter.mp hz
  have nl : L.card = 7 := by
    unfold L; rw [card_sdiff_of_subset (b.inside x hx),b.rows,b.len x hx]
  have len (z) (hz : z ∈ G) : (P z).card = 3 := by
    have e := card_sdiff_add_card_inter (A z) (A x)
    rw [inter_comm,(ng z hz).2,nt,b.len z (ng z hz).1] at e
    unfold P; omega
  have inc (z) (hz : z ∈ G) : P z ⊆ L := by
    intro r hr
    obtain ⟨a,c⟩ := mem_sdiff.mp hr
    exact mem_sdiff.mpr ⟨b.inside z (ng z hz).1 a,c⟩
  have l (y) (hy : y ∈ G) :
      2*(multiplicity S A x + G.card + ∑ z ∈ G, (P y ∩ P z).card) ≤ S.card := by
    have step (z) (_ : z ∈ S) :
        (if A z = A x then 1 else 0) +
        (if A x ∩ A z = T then 1+(P y ∩ P z).card else 0) ≤ (A y ∩ A z).card-3 := by
      by_cases e : A z = A x
      · rw [e,inter_self,inter_comm (A y), (ng y hy).2,nt,ite_eq_left (rfl : A x = A x),
          ite_eq_right (show A x ≠ T by intro h; have := b.len x hx; rw [h,nt] at this; contradiction)]
      rw [ite_eq_right e]
      split
      · rename_i f
        have c := card_sdiff_add_card_inter (A y ∩ A z) (A x)
        have g : A y ∩ A z ∩ A x = T := by
          calc
            _ = (A x ∩ A y) ∩ (A x ∩ A z) := by ext; simp only [mem_inter]; grind
            _ = T := by rw [(ng y hy).2,f,inter_self]
        have a : (A y ∩ A z) \ A x = P y ∩ P z := by
          ext; simp only [P,mem_sdiff,mem_inter]; grind
        rw [g,nt,a] at c
        omega
      simp
    have t := sum_le_sum step
    rw [sum_add_distrib,← card_filter,← sum_filter,sum_add_distrib,sum_const,smul_eq_mul] at t
    have a := budget b (ng y hy).1
    unfold multiplicity G
    unfold group
    omega
  have e := sum_le_sum l
  rw [← mul_sum,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at e
  have sq := outsideSq L G P nl inc len
  change 32*G.card + 14*multiplicity S A x ≤ 7*S.card
  by_cases h : 0 < G.card
  · apply Nat.le_of_mul_le_mul_left _ h
    grind
  have := maxMass b hx
  omega

end LeapsInBounds.Proofs.QuadTrace
