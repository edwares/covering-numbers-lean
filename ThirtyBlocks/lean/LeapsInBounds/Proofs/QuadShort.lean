module
public import LeapsInBounds.Proofs.QuadMax
public import LeapsInBounds.Proofs.QuadAlign
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Reduction through singletons in the actual low links. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadShort
open Finset LeapsInBounds.CoveringDesign QuadLower QuadLinks QuadTrace QuadPure QuadMax
open QuadCut QuadFamily QuadAlign

variable {v k : ℕ} {B : Finset (Finset (Fin v))} {x y z : Fin v}

/-- A local inequality on a balanced family, with repetitions retained. -/
def LocalTests : Prop :=
  ∀ {ι α : Type} [DecidableEq α] {S : Finset ι} {R : Finset α} {A : ι → Finset α},
    Balanced S R A → S.card ≤ 66 → ∀ i ∈ S, Test S A i

def Models (B : Finset (Finset (Fin v))) (q : ℕ) : Prop :=
  ∀ w ∈ low B, Model (univ.erase w) (col B w) (link B w) q

theorem models (tests : LocalTests) (hv : v+1 = 2*k) (hk : 10 ≤ k) (top : k ≤ 34)
    (hB : IsCovering v k 4 B) (hx : x ∈ low B) :
    ∃ q, k = 4*q+1 ∧ Models B q := by
  have card (w : Fin v) : (univ.erase w).card = v-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have s (w) (hw : w ∈ low B) :=
    extract (atLow hv hk hB hw) (tests (atLow hv hk hB hw) (by rw [card]; omega))
  obtain ⟨q,e⟩ := divisible (atLow hv hk hB hx) (card_pos.mp (by rw [card]; omega)) (s x hx)
  rw [card] at e
  exact ⟨q,by omega,fun w hw => ⟨atLow hv hk hB hw,s w hw,by rw [card]; omega⟩⟩

/-- A fourth low point sees three different supports sharing exactly the
    same four rows pairwise. This contradicts the local equality structure
    in its own link. No class enumeration is used. -/
theorem single {q} (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hb : B.card ≤ 29) (links : Models B q) (hs : 4 ≤ (low B).card)
    (hx : x ∈ low B) (hy : y ∈ low B) (yx : y ≠ x) (zx : z ≠ x)
    (same : link B x z = link B x y) : z = y := by
  by_contra zy
  have h : ¬ low B ⊆ {x,y,z} := fun sub =>
    (show ¬ (low B).card ≤ 3 by omega) ((card_le_card sub).trans card_le_three)
  obtain ⟨w,hw,hn⟩ := not_subset.mp h
  simp only [mem_insert,mem_singleton,not_or] at hn
  obtain ⟨wx,wy,wz⟩ := hn
  obtain ⟨_,_,n⟩ := repeated hv hk hB hb hx hy hw yx zx zy wx wy wz same
  have a := partner hv hk hB hx hy yx zx zy same
  have b : link B y z = link B x y := by
    ext r
    have e := Finset.ext_iff.mp a r
    simp only [link,front,mem_inter,mem_union] at e ⊢
    grind
  have ew (u t : Fin v) : link B w u ∩ link B w t = link B u t ∩ col B w := by
    ext; simp only [link,mem_inter]; grind
  apply noCommon (links w hw) (mem_erase.mpr ⟨Ne.symm wx,mem_univ _⟩)
    (mem_erase.mpr ⟨Ne.symm wy,mem_univ _⟩) (mem_erase.mpr ⟨Ne.symm wz,mem_univ _⟩)
  · rw [ew]; exact n
  · rw [ew,ew,same]
  rw [ew,ew,b]

theorem limit {q} (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hb : B.card ≤ 29) (links : Models B q) (hq : 3 ≤ q) (hx : x ∈ low B) :
    (low B).card ≤ 5 := by
  by_contra s
  have sub : (low B).erase x ⊆ univ.erase x := erase_subset_erase _ (subset_univ _)
  have l := singles (links x hx) hq sub (fun y hy z hz =>
    single hv hk hB hb links (by omega) hx (mem_erase.mp hy).2 (mem_erase.mp hy).1 (mem_erase.mp hz).1)
  rw [card_erase_of_mem hx] at l
  omega

theorem lower29 (tests : LocalTests) (k : ℕ) (hk : 10 ≤ k) : LowerBound (2*k-1) k 4 29 := by
  by_cases h : 35 ≤ k
  · exact fun B hB => le_trans (by decide) (QuadFrame.lower35 k h B hB)
  intro B hB
  by_contra short
  have hi := Nat.mul_le_mul_right k (show B.card ≤ 28 by omega)
  have hv : 2*k-1+1 = 2*k := by omega
  have := many hv hk hB
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (low B).card by omega)
  obtain ⟨q,f,g⟩ := models tests hv hk (by omega) hB hx
  have := limit hv hk hB (by omega) g (by omega) hx
  omega

theorem reduce (tests : LocalTests) (k : ℕ) (hk : 16 ≤ k)
    (special : ∀ A : Rows, IsCovering 33 17 4 A → A.card = 29 →
      Models A 4 → Profiles A) : LowerBound (2*k-1) k 4 30 := by
  by_cases h : 35 ≤ k
  · exact QuadFrame.lower35 k h
  intro B hB
  by_contra short
  have bb := lower29 tests k (by omega) B hB
  have hb : B.card = 29 := by omega
  have hv : 2*k-1+1 = 2*k := by omega
  have l := many hv (by omega) hB
  rw [hb] at l
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (low B).card by omega)
  obtain ⟨q,f,g⟩ := models tests hv (by omega) (by omega) hB hx
  have hi := limit hv (by omega) hB hb.le g (by omega) hx
  have ek : k = 17 := by omega
  subst k
  have eq : q = 4 := by omega
  subst q
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((low B).erase x).card by
    rw [card_erase_of_mem hx]; omega)
  obtain ⟨ne,hw⟩ := mem_erase.mp hw
  rcases glue hB (special B hB hb g) x hx w hw ne with ⟨p,hp,⟨m⟩⟩|⟨m⟩
  · exact smallCover hB hb hx hw ne hi hp m
  exact fullCover hB hb hx hw ne (Classical.choice m)

end LeapsInBounds.Proofs.QuadShort
