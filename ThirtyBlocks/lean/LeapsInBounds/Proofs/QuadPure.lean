module
public import LeapsInBounds.Proofs.QuadTrace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! The equality case of the trace inequality implies 8-divisibility.
    No choice of Fano coordinates or minimality of the link is needed here. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadPure
open Finset LeapsInBounds.CoveringDesign QuadLower QuadLinks QuadTrace
variable {ι α : Type} [DecidableEq α]
variable {S : Finset ι} {R : Finset α} {A : ι → Finset α} {x y z : ι} {T : Finset α}

/-- Only the following part of the local equality description is needed.
    Four-traces contain an attained triple. Every positive triple fibre has
    half of the indices containing its triple. -/
structure Sharp (S : Finset ι) (A : ι → Finset α) (x : ι) : Prop where
  width (y : ι) : y ∈ S → A y ≠ A x → (A x ∩ A y).card ≤ 4
  line (z : ι) : z ∈ S → (A x ∩ A z).card = 4 →
    ∃ y ∈ S, (A x ∩ A y).card = 3 ∧ A x ∩ A y ⊆ A z
  half (y : ι) : y ∈ S → (A x ∩ A y).card = 3 →
    2*(group S A x (A x ∩ A y)).card = (holders S A (A x ∩ A y)).card

def Pure (S : Finset ι) (A : ι → Finset α) (x : ι) :=
  ∀ y ∈ S, A y ≠ A x → (A x ∩ A y).card = 3

theorem noTriangle (b : Balanced S R A) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (n : T.card = 3) (xy : A x ∩ A y = T) (xz : A x ∩ A z = T) :
    A y ∩ A z ≠ T := by
  intro yz
  have e : (A x ∪ A y) ∩ A z = T := by rw [union_inter_distrib_right,xz,yz,union_self]
  have l := card_le_card (union_subset
    (union_subset (b.inside x hx) (b.inside y hy)) (b.inside z hz))
  have t := card_union_add_card_inter (A x) (A y)
  have u := card_union_add_card_inter (A x ∪ A y) (A z)
  rw [e,n,b.len z hz] at u
  rw [b.rows] at l
  rw [xy,n,b.len x hx,b.len y hy] at t
  omega

theorem sides (b : Balanced S R A) (s : ∀ i ∈ S, Sharp S A i)
    (hx : x ∈ S) (hy : y ∈ S) (n : T.card = 3) (xy : A x ∩ A y = T)
    (hz : z ∈ S) (tz : T ⊆ A z) (xz : A x ∩ A z ≠ T) :
    A y ∩ A z = T := by
  classical
  have a := (s x hx).half y hy (xy ▸ n)
  have yx : A y ∩ A x = T := (inter_comm _ _).trans xy
  have c := (s y hy).half x hx (yx ▸ n)
  rw [xy] at a
  rw [yx] at c
  have d : Disjoint (group S A x T) (group S A y T) := by
    apply disjoint_left.mpr
    intro w hw h
    exact noTriangle b hx hy (mem_filter.mp hw).1 n xy (mem_filter.mp hw).2 (mem_filter.mp h).2
  have e : group S A x T ∪ group S A y T = holders S A T := by
    apply eq_of_subset_of_card_le
    · intro i hi
      rcases mem_union.mp hi with h|h <;> obtain ⟨hi,r⟩ := mem_filter.mp h <;>
        exact mem_filter.mpr ⟨hi,r.symm.subset.trans inter_subset_right⟩
    rw [card_union_of_disjoint d]
    omega
  have mem : z ∈ holders S A T := mem_filter.mpr ⟨hz,tz⟩
  rw [← e] at mem
  exact (mem_filter.mp ((mem_union.mp mem).resolve_left (fun h => xz (mem_filter.mp h).2))).2

/-- If x,z meet four times then the opposite group consists of copies of one
    heavier support. Two different supports on both sides would use ≥17 rows. -/
theorem opposite (b : Balanced S R A) (s : ∀ i ∈ S, Sharp S A i)
    (hx : x ∈ S) (hz : z ∈ S) (four : (A x ∩ A z).card = 4) :
    ∃ y ∈ S, (A x ∩ A y).card = 3 ∧ A x ∩ A y ⊆ A z ∧
      multiplicity S A x < multiplicity S A y := by
  classical
  obtain ⟨y,hy,n,tz⟩ := (s x hx).line z hz four
  let T := A x ∩ A y
  have nt : T.card = 3 := n
  have xz : A x ∩ A z ≠ T := by intro e; rw [e,nt] at four; contradiction
  have yz := sides b s hx hy nt rfl hz tz xz
  have same (w) (hw : w ∈ group S A x T) : A w = A y := by
    obtain ⟨hw,xw⟩ := mem_filter.mp hw
    have wz := sides b s hx hw nt xw hz tz xz
    by_contra ne
    have e : (A y ∪ A w) ∩ (A x ∪ A z) = T := by
      rw [union_inter_distrib_right,inter_union_distrib_left,inter_union_distrib_left,
        yz,wz,inter_comm (A w) (A x),xw,inter_comm (A y) (A x)]
      simp [T]
    have u := card_union_add_card_inter (A x) (A z)
    have v := card_union_add_card_inter (A y) (A w)
    have q := card_union_add_card_inter (A y ∪ A w) (A x ∪ A z)
    have l := card_le_card (union_subset (union_subset (b.inside y hy) (b.inside w hw))
      (union_subset (b.inside x hx) (b.inside z hz)))
    rw [b.len x hx,b.len z hz] at u
    rw [b.len y hy,b.len w hw] at v
    rw [e,nt] at q
    rw [b.rows] at l
    have := (s y hy).width w hw ne
    omega
  have lo : (group S A x T).card ≤ multiplicity S A y := by
    apply card_le_card
    intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,same w hw⟩
  have hi : multiplicity S A x < (group S A y T).card := by
    apply card_lt_card
    constructor
    · intro w hw
      obtain ⟨hw,e⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hw,by rw [e,inter_comm]⟩
    intro sub
    have eq := (mem_filter.mp (sub (mem_filter.mpr ⟨hz,yz⟩))).2
    rw [eq,inter_self,b.len x hx] at four
    contradiction
  have a := (s x hx).half y hy n
  have c := (s y hy).half x hx (by rw [inter_comm]; exact n)
  rw [inter_comm (A y)] at c
  unfold T at hi lo
  exact ⟨y,hy,n,tz,by omega⟩

theorem heavier (b : Balanced S R A) (s : ∀ i ∈ S, Sharp S A i)
    (hx : x ∈ S) (hz : z ∈ S) (four : (A x ∩ A z).card = 4) :
    ∃ y ∈ S, multiplicity S A x < multiplicity S A y := by
  obtain ⟨y,hy,_,_,lt⟩ := opposite b s hx hz four
  exact ⟨y,hy,lt⟩

theorem pureSize (b : Balanced S R A) (hx : x ∈ S) (p : Pure S A x) :
    8*multiplicity S A x = S.card := by
  have a := budget b hx
  have e (y) (hy : y ∈ S) :
      (A x ∩ A y).card-3 = 4*(if A y = A x then 1 else 0) := by
    split
    · rename_i h; rw [h,inter_self,b.len x hx]
    · rename_i h; rw [p y hy h]
  rw [sum_congr rfl e,← mul_sum,← card_filter] at a
  unfold multiplicity
  omega

theorem divisible (b : Balanced S R A) (ne : S.Nonempty)
    (s : ∀ i ∈ S, Sharp S A i) : 8 ∣ S.card := by
  obtain ⟨x,hx,hm⟩ := exists_max_image S (multiplicity S A) ne
  have p : Pure S A x := by
    intro z hz nz
    have hi := (s x hx).width z hz nz
    have lo := b.pair x z hx hz
    by_contra h
    obtain ⟨y,hy,e⟩ := heavier b s hx hz (by omega)
    exact (Nat.not_lt.mpr (hm y hy)) e
  exact ⟨_,(pureSize b hx p).symm⟩

/-- The integer scaling turns the directed-edge sum into a positive multiple
    of the local rational score in trace/README.md. -/
def scale (S : Finset ι) (A : ι → Finset α) (T : Finset α) :=
  Nat.factorial 66 / (holders S A T).card

def localScore (S : Finset ι) (A : ι → Finset α) (x : ι) :=
  ∑ y ∈ S, score S A (scale S A) x y

theorem scaled (hn : S.card ≤ 66) (T : Finset α) (h : (holders S A T).Nonempty) :
    scale S A T * (holders S A T).card = Nat.factorial 66 :=
  Nat.div_mul_cancel (Nat.dvd_factorial (card_pos.mpr h) ((card_filter_le _ _).trans hn))

/-- The local certificate has to prove these alternatives at a SINGLE anchor.
    This does not assume a global octet, divisibility, or a classification. -/
def Test (S : Finset ι) (A : ι → Finset α) (x : ι) : Prop :=
  0 < localScore S A x ∨ (localScore S A x = 0 ∧ Sharp S A x)

theorem extract (b : Balanced S R A) (h : ∀ i ∈ S, Test S A i) :
    ∀ i ∈ S, Sharp S A i := by
  have a (i) (hi : i ∈ S) : 0 ≤ localScore S A i :=
    (h i hi).elim (fun z => z.le) (fun z => z.1.ge)
  have e : ∀ i ∈ S, localScore S A i = 0 := equality b (scale S A) a
  intro i hi
  exact ((h i hi).resolve_left (by rw [e i hi]; omega)).2

/-- A single seven-position test on the link at one low point suffices for
    all parameters outside residue 1 modulo 4. -/
theorem lowDivides {v k : ℕ} {B : Finset (Finset (Fin v))} {w : Fin v}
    (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B) (hw : w ∈ low B)
    (h : ∀ i ∈ univ.erase w, Test (univ.erase w) (link B w) i) : 4 ∣ k-1 := by
  have b := atLow hv hk hB hw
  have e : (univ.erase w).card = v-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have a := divisible b (card_pos.mp (by omega)) (extract b h)
  omega

theorem nonResidue (k : ℕ) (hk : 16 ≤ k) (hr : k % 4 ≠ 1)
    (test : ∀ B : Finset (Finset (Fin (2*k-1))), IsCovering (2*k-1) k 4 B →
      B.card ≤ 29 → ∀ w ∈ low B, ∀ i ∈ univ.erase w,
        Test (univ.erase w) (link B w) i) : LowerBound (2*k-1) k 4 30 := by
  intro B hB
  by_contra h
  have hv : 2*k-1+1 = 2*k := by omega
  have m := many hv (by omega) hB
  have n := Nat.mul_le_mul_right k (show B.card ≤ 29 by omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (low B).card by omega)
  have := lowDivides hv (by omega) hB hw (test B hB (by omega) w hw)
  omega

end LeapsInBounds.Proofs.QuadPure
