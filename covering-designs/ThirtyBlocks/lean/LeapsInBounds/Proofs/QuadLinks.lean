module
public import LeapsInBounds.Proofs.QuadLower
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Incidence lemmas with the actual blocks of a Leaps covering as positions.
    We can work directly with the real block count, avoiding padding. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadLinks
open Finset LeapsInBounds.CoveringDesign QuadLower

variable {v k : ℕ} {B : Finset (Finset (Fin v))} {x y z w : Fin v}

def col (B : Finset (Finset (Fin v))) (x : Fin v) := B.filter (x ∈ ·)
def link (B : Finset (Finset (Fin v))) (x y : Fin v) := col B x ∩ col B y
def front (B : Finset (Finset (Fin v))) (x y : Fin v) := col B x ∪ col B y
def back (B : Finset (Finset (Fin v))) (x y : Fin v) := B \ front B x y

theorem contained (B : Finset (Finset (Fin v))) (x : Fin v) : col B x ⊆ B :=
  filter_subset _ _

theorem extendMult {S : Finset (Fin v)} {i m : ℕ} (hi : S.card ≤ i) (hv : i ≤ v)
    (h : ∀ T, T.card = i → m ≤ mult B T) : m ≤ mult B S := by
  obtain ⟨T,hst,_,ht⟩ := exists_subsuperset_card_eq (subset_univ S) hi (by simpa)
  apply (h _ ht).trans
  apply card_le_card
  intro b hb
  obtain ⟨hb,htb⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hb,hst.trans htb⟩

theorem colCard (B : Finset (Finset (Fin v))) (x : Fin v) : (col B x).card = mult B {x} := by
  simp [col,mult]

theorem linkCard (B : Finset (Finset (Fin v))) (x y : Fin v) :
    (link B x y).card = mult B {y,x} := by
  unfold link col mult
  congr 1
  ext
  simp [insert_subset_iff]
  grind

theorem len (hx : x ∈ low B) : (col B x).card = 14 := (colCard _ _).trans (mem_filter.mp hx).2

theorem seven (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hx : x ∈ low B) (hy : y ≠ x) : (link B x y).card = 7 :=
  (linkCard _ _ _).trans (tight hv hk hB hx hy)

theorem meet2 (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B) (x y : Fin v) :
    7 ≤ (col B x ∩ col B y).card := by
  change 7 ≤ (link B x y).card
  rw [linkCard]
  exact extendMult card_le_two (by omega) (pairs hv hk hB)

theorem meet3 (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B) (x y z : Fin v) :
    3 ≤ (col B x ∩ col B y ∩ col B z).card := by
  have e : col B x ∩ col B y ∩ col B z = B.filter ({x,y,z} ⊆ ·) := by
    ext; simp [col,insert_subset_iff]; grind
  rw [e]
  exact extendMult card_le_three (by omega) (triples hv hk hB)

theorem meet4 (hv : 4 ≤ v) (hB : IsCovering v k 4 B) (x y z w : Fin v) :
    1 ≤ (col B x ∩ col B y ∩ col B z ∩ col B w).card := by
  have e : col B x ∩ col B y ∩ col B z ∩ col B w = B.filter ({x,y,z,w} ⊆ ·) := by
    ext; simp [col,insert_subset_iff]; grind
  rw [e]
  apply extendMult card_le_four hv
  intro T ht
  obtain ⟨a,ha,hs⟩ := hB.2 T ht
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hs⟩⟩

/-- Exact marginals of a low link, counting repeated point supports. -/
theorem balance (hB : IsCovering v k 4 B) {z : Finset (Fin v)} (ha : z ∈ col B x) :
    ((univ.erase x).filter (fun y => z ∈ link B x y)).card = k-1 := by
  obtain ⟨hb,hx⟩ := mem_filter.mp ha
  have e : (univ.erase x).filter (fun y => z ∈ link B x y) = z.erase x := by
    ext; simp [link,col,hb,hx]
  rw [e,card_erase_of_mem hx,hB.1 z hb]

theorem linkTriple (hv : 4 ≤ v) (hB : IsCovering v k 4 B) (x y z w : Fin v) :
    (link B x y ∩ link B x z ∩ link B x w).Nonempty := by
  obtain ⟨b,hb⟩ := card_pos.mp (meet4 hv hB x y z w)
  exact ⟨b,by simp only [link,mem_inter] at *; grind⟩

theorem frontLen (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hx : x ∈ low B) (hy : y ∈ low B) (h : y ≠ x) : (front B x y).card = 21 := by
  have e := card_union_add_card_inter (col B x) (col B y)
  have q := seven hv hk hB hx h
  unfold link at q
  unfold front
  rw [len hx,len hy,q] at e
  omega

theorem backLen (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hx : x ∈ low B) (hy : y ∈ low B) (h : y ≠ x) : (back B x y).card = B.card-21 := by
  unfold back
  rw [card_sdiff_of_subset (show front B x y ⊆ B from union_subset (contained _ _) (contained _ _)),frontLen hv hk hB hx hy h]

theorem partition {S L : Finset (Finset (Fin v))} (hs : S ⊆ B) :
    (L ∩ S).card + ((B \ L) ∩ S).card = S.card := by
  have e : (B \ L) ∩ S = S \ L := by
    ext a
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
  rw [e,inter_comm, Nat.add_comm,card_sdiff_add_card_inter]

theorem frontCount (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hx : x ∈ low B) (hy : y ∈ low B) (wx : w ≠ x) (wy : w ≠ y) :
    (front B x y ∩ col B w).card + (link B x y ∩ col B w).card = 14 := by
  have e := card_union_add_card_inter (link B x w) (link B y w)
  rw [seven hv hk hB hx wx,seven hv hk hB hy wy] at e
  have u : link B x w ∪ link B y w = front B x y ∩ col B w := by
    ext; simp only [link,front,mem_union,mem_inter]; grind
  have i : link B x w ∩ link B y w = link B x y ∩ col B w := by
    ext; simp only [link,mem_inter]; grind
  rw [u,i] at e
  exact e

/-- A partner of y has exactly the seven common rows in the front. -/
theorem partner (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hx : x ∈ low B) (hy : y ∈ low B) (yx : y ≠ x) (zx : z ≠ x) (zy : z ≠ y)
    (same : link B x z = link B x y) : front B x y ∩ col B z = link B x y := by
  have sub : link B x y ⊆ front B x y ∩ col B z := by
    intro a ha
    have h := mem_inter.mp ha
    exact mem_inter.mpr ⟨mem_union_left _ h.1,(mem_inter.mp (same.symm ▸ ha : a ∈ link B x z)).2⟩
  have p := frontCount hv hk hB hx hy zx zy
  have t := seven hv hk hB hx yx
  rw [inter_eq_left.mpr (sub.trans inter_subset_right)] at p
  exact (eq_of_subset_of_card_le sub (by omega)).symm

/-- Works even at s = 3 provided w is explicitly distinct from the chosen partner. -/
theorem repeated (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hb : B.card ≤ 29) (hx : x ∈ low B) (hy : y ∈ low B) (hw : w ∈ low B)
    (yx : y ≠ x) (zx : z ≠ x) (zy : z ≠ y) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z)
    (same : link B x z = link B x y) :
    B.card = 29 ∧ z ∈ low B ∧ (link B x y ∩ col B w).card = 4 := by
  let D := back B x y
  have dn : D.card = B.card-21 := backLen hv hk hB hx hy yx
  have zf := partner hv hk hB hx hy yx zx zy same
  have b (u) : (front B x y ∩ col B u).card + (D ∩ col B u).card = (col B u).card :=
    partition (contained _ _)
  have zb := b z
  rw [zf,seven hv hk hB hx yx,colCard] at zb
  have dz := deg hv hk hB z
  have wb := b w
  rw [len hw] at wb
  have f := frontCount hv hk hB hx hy wx wy
  have c : (front B x y ∩ (col B z ∩ col B w)).card +
      (D ∩ (col B z ∩ col B w)).card = (col B z ∩ col B w).card :=
    partition (inter_subset_left.trans (contained _ _))
  rw [← inter_assoc,zf,inter_comm (col B z),show (col B w ∩ col B z).card = 7 from
    seven hv hk hB hw (Ne.symm wz)] at c
  have bound := card_union_add_card_inter (D ∩ col B w) (D ∩ col B z)
  have lim := card_le_card (union_subset (s := D ∩ col B w) (t := D ∩ col B z)
    (inter_subset_left : D ∩ col B w ⊆ D) inter_subset_left)
  have eq : (D ∩ col B w) ∩ (D ∩ col B z) = D ∩ (col B w ∩ col B z) := by
    ext; simp only [mem_inter]; grind
  have up := card_le_card (inter_subset_left :
    (D ∩ col B w) ∩ (D ∩ col B z) ⊆ D ∩ col B w)
  rw [eq] at up bound
  exact ⟨by omega,mem_filter.mpr ⟨mem_univ _,by omega⟩,by omega⟩

end LeapsInBounds.Proofs.QuadLinks
