module
public import LeapsInBounds.Proofs.QuadBridge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! From the geometry on the first 21 rows to the two eight-row contradictions.
    F contains the rows through either marked point. Nothing geometric about D
    is input. Pair, triple and quadruple counts here allow repeated arguments. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadMarked
open Finset QuadBridge

variable {α : Type} [DecidableEq α] {n : ℕ}

/-- Incidence on a set of points, split into old positions and eight remaining ones. -/
structure Split (F : Fin n → Finset α) (D : Fin n → Finset (Fin 8)) : Prop where
  two (i j : Fin n) : 7 ≤ (F i ∩ F j).card + (D i ∩ D j).card
  three (i j k : Fin n) :
    3 ≤ (F i ∩ F j ∩ F k).card + (D i ∩ D j ∩ D k).card
  four (i j k l : Fin n) :
    1 ≤ (F i ∩ F j ∩ F k ∩ F l).card + (D i ∩ D j ∩ D k ∩ D l).card

/-- The small-mark interface is exclusively about rows through x or y.
    Q groups the other partners with the matched V. The chosen v need
    only come from the latter. The group label prevents reuse of a bad point. -/
structure Small (F : Fin 31 → Finset α) where
  P : Fin 4 → Finset (Fin 31)
  Q : Fin 4 → Finset (Fin 31)
  v : Fin 4 → Fin 31
  label : Fin 31 → Fin 4
  np (g) : (P g).card = 4
  nq (g) : (Q g).card = 3
  dis (g i) : i ∈ P g → i ∉ Q g
  marked (g) : v g ∈ Q g
  belongs (g i) : i ∈ P g → label i = g
  matched (g) : label (v g) = g
  sizeP (g i) : i ∈ P g → (F i).card = 11
  sizeV (g) : (F (v g)).card = 10
  near (g i j) : i ∈ P g → j ∈ Q g → (F i ∩ F j).card ≤ 3
  far (g i j) : i ∈ P g → j ∉ P g → (F i ∩ F j).card ≤ 5

theorem smallImpossible {F : Fin 31 → Finset α} {D : Fin 31 → Finset (Fin 8)}
    (m : Small F) (h : Split F D)
    (bad : (univ.filter (fun i => 15 < (F i).card + (D i).card)).card ≤ 3)
    (cap : ∀ r, load D r ≤ 17) : False := by
  let H := univ.filter (fun i => 15 < (F i).card + (D i).card)
  obtain ⟨g,hg⟩ : ∃ g, g ∉ H.image m.label := by
    by_contra hn
    have e : univ ⊆ H.image m.label := by
      intro i _
      exact Classical.byContradiction (fun hi => hn ⟨i,hi⟩)
    have t := (card_le_card e).trans card_image_le
    simp only [card_univ,Fintype.card_fin] at t
    change H.card ≤ 3 at bad
    omega
  have ok (i) (hi : m.label i = g) : (F i).card + (D i).card ≤ 15 := by
    by_contra h'
    exact hg (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩,hi⟩)
  have near (i j) (hi : i ∈ m.P g) (hj : j ∈ m.Q g) : 4 ≤ (D i ∩ D j).card := by
    have := m.near g i j hi hj
    have := h.two i j
    omega
  have len (i) (hi : i ∈ m.P g) : (D i).card = 4 := by
    have t := (near i _ hi (m.marked g)).trans (card_le_card inter_subset_left)
    have := ok i (m.belongs g i hi)
    rw [m.sizeP g i hi] at this
    omega
  have sub (i j) (hi : i ∈ m.P g) (hj : j ∈ m.Q g) : D i ⊆ D j := by
    apply inter_eq_left.mp
    exact eq_of_subset_of_card_le inter_subset_left ((len i hi).le.trans (near i j hi hj))
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (m.P g).card by rw [m.np]; decide)
  have u := ok _ (m.matched g)
  rw [m.sizeV] at u
  refine caseI (D z) (D (m.v g)) D (m.P g) (m.Q g) (m.np g) (m.nq g)
    (m.dis g) (len z hz) (by omega) (sub z _ hz (m.marked g))
    (fun i hi => ⟨sub i _ hi (m.marked g),len i hi⟩)
    (fun j hj => sub z j hz hj) ?_ (fun r _ => cap r)
  intro i
  by_cases hi : i ∈ m.P g
  · have a := card_le_card (union_subset (sub z _ hz (m.marked g)) (sub i _ hi (m.marked g)))
    have := card_union_add_card_inter (D z) (D i)
    have := len z hz
    have := len i hi
    omega
  have := m.far g z i hz hi
  have := h.two z i
  omega

def countAt (D : Fin n → Finset (Fin 8)) (I : Finset (Fin n)) (r : Fin 8) :=
  (I.filter (fun i => r ∈ D i)).card

theorem exchange (D : Fin n → Finset (Fin 8)) (I : Finset (Fin n)) (R : Finset (Fin 8)) :
    ∑ i ∈ I, (R ∩ D i).card = ∑ r ∈ R, countAt D I r := by
  have e (i) : R ∩ D i = R.filter (· ∈ D i) := by ext; simp
  simp only [e, countAt, card_filter]
  rw [sum_comm]

/-- All four points on I have four entries each. A row with a entries on I
    contributes at most a(14-a) cross incidences, with equality in the
    total tangent bound 4+10a only at a=2. -/
theorem balanced {D : Fin 28 → Finset (Fin 8)} {I : Finset (Fin 28)}
    (hi : I.card = 4) (len : ∀ i, (D i).card = 4)
    (cap : ∀ r, load D r ≤ 14)
    (cross : ∀ i ∈ I, ∀ j ∉ I, 2 ≤ (D i ∩ D j).card) :
    ∀ r, countAt D I r = 2 := by
  let O := univ \ I
  have no : O.card = 24 := by
    rw [show O = _ from rfl,card_sdiff_of_subset (subset_univ _), hi,card_univ,Fintype.card_fin]
  have line (i) (h : i ∈ I) : 48 ≤ ∑ r ∈ D i, countAt D O r := by
    rw [← exchange]
    have step (j) (hj : j ∈ O) := cross i h j (mem_sdiff.mp hj).2
    have l := sum_le_sum step
    rw [sum_const,smul_eq_mul,no] at l
    exact l
  have total := sum_le_sum line
  rw [sum_const,smul_eq_mul,hi] at total
  have changeSum (f : Fin 8 → ℕ) :
      ∑ i ∈ I, ∑ r ∈ D i, f r = ∑ r, countAt D I r * f r := by
    have aux (i) : ∑ r ∈ D i, f r = ∑ r, if r ∈ D i then f r else 0 := by simp
    simp only [aux,countAt,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
  rw [changeSum] at total
  have ct := exchange D I univ
  simp [len,hi] at ct
  have cap' (r) : countAt D I r + countAt D O r ≤ 14 := by
    have a := sum_sdiff (f := fun i => if r ∈ D i then 1 else 0) (subset_univ I)
    simp only [← card_filter] at a
    have b := cap r
    unfold load at b
    unfold countAt O
    omega
  have slope (r) (_ : r ∈ univ) : countAt D I r * countAt D O r ≤ 4 + 10*countAt D I r := by
    have t : ∀ a b : Fin 15, a.val+b.val ≤ 14 → a.val*b.val ≤ 4+10*a.val := by decide +kernel
    have := cap' r
    exact t ⟨countAt D I r,by omega⟩ ⟨countAt D O r,by omega⟩ this
  have u := sum_le_sum slope
  rw [sum_add_distrib,← mul_sum,← ct,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at u
  have eq := (sum_eq_sum_iff_of_le slope).mp (by
    rw [sum_add_distrib,← mul_sum,← ct,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
    omega)
  intro r
  have t : ∀ a b : Fin 15, a.val+b.val ≤ 14 → a.val*b.val = 4+10*a.val → a.val = 2 := by
    decide +kernel
  have h := cap' r
  exact t ⟨countAt D I r,by omega⟩ ⟨countAt D O r,by omega⟩ h (eq r (mem_univ _))

/-- The first pencil contributes I and two chosen points each from J and K.
    E comprises I and all points off that pencil. z is an unchosen K point. -/
structure Pencil (F : Fin 28 → Finset α) where
  I : Finset (Fin 28)
  J : Finset (Fin 28)
  K : Finset (Fin 28)
  E : Finset (Fin 28)
  z : Fin 28
  hi : I.card = 4
  hj : J.card = 2
  hk : K.card = 2
  he : E.card = 20
  jk : Disjoint J K
  ce (i) : i ∈ J ∪ K → i ∉ E
  ie : I ⊆ E
  zc : z ∉ J ∪ K
  ze : z ∉ E
  len (i) : (F i).card = 11
  cross (i j) : i ∈ I → j ∉ I → (F i ∩ F j).card ≤ 5
  triple (j k i) : j ∈ J → k ∈ K → i ∈ I → (F j ∩ F k ∩ F i).card ≤ 1
  outside (j k i u) : j ∈ J → k ∈ K → i ∈ I → u ∈ E → u ∉ I →
    (F j ∩ F k ∩ F i ∩ F u).card = 0
  last (j) : j ∈ J → (F j ∩ F z).card ≤ 6

theorem pencilImpossible {F : Fin 28 → Finset α} {D : Fin 28 → Finset (Fin 8)}
    (p : Pencil F) (h : Split F D) (deg : ∀ i, (F i).card + (D i).card = 15)
    (cap : ∀ r, load D r ≤ 14) : False := by
  have len (i) : (D i).card = 4 := by
    have := deg i
    rw [p.len] at this
    omega
  have cross (i) (hi : i ∈ p.I) (j) (hj : j ∉ p.I) : 2 ≤ (D i ∩ D j).card := by
    have := p.cross i j hi hj
    have := h.two i j
    omega
  have bal := balanced p.hi len cap cross
  have hits (R : Finset (Fin 8)) (n : ℕ) (hr : ∀ i ∈ p.I, n ≤ (R ∩ D i).card) :
      4*n ≤ 2*R.card := by
    have a := sum_le_sum hr
    rw [exchange,sum_const,smul_eq_mul,p.hi] at a
    simp only [bal,sum_const,smul_eq_mul] at a
    rwa [Nat.mul_comm 2]
  have same (j k) (hj : j ∈ p.J) (hk : k ∈ p.K) : D j = D k := by
    have q (i) (hi : i ∈ p.I) : 2 ≤ (D j ∩ D k ∩ D i).card := by
      have := p.triple j k i hj hk hi
      have := h.three j k i
      omega
    have r := hits _ _ q
    have e := len j
    have f := len k
    exact (eq_of_subset_of_card_le inter_subset_left (show (D j).card ≤ (D j ∩ D k).card by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega))
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < p.J.card by rw [p.hj]; decide)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < p.K.card by rw [p.hk]; decide)
  have jk := same j k hj hk
  have cs (i) (hi : i ∈ p.J ∪ p.K) : D j ⊆ D i := by
    rcases mem_union.mp hi with h'|h'
    · exact (jk.trans (same i k h' hk).symm).subset
    exact (same j i hj h').subset
  have es (u) (hu : u ∈ p.E) : 2 ≤ (D j ∩ D u).card := by
    by_cases hi : u ∈ p.I
    · rw [inter_comm]
      exact cross u hi j (fun a => p.ce j (mem_union_left _ hj) (p.ie a))
    have q (i) (hi' : i ∈ p.I) : 1 ≤ (D j ∩ D u ∩ D i).card := by
      have a := h.four j k i u
      rw [p.outside j k i u hj hk hi' hu hi, ← jk, inter_self,Nat.zero_add] at a
      rwa [inter_assoc,inter_comm (D u),← inter_assoc]
    have := hits _ _ q
    omega
  have hz := h.two j p.z
  have := p.last j hj
  exact caseII (D j) D (p.J ∪ p.K) p.E
    (by rw [card_union_of_disjoint p.jk,p.hj,p.hk]) p.he p.ce (len j)
    cs es p.z p.zc p.ze (by omega) (fun r _ => cap r)

end LeapsInBounds.Proofs.QuadMarked
