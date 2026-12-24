module

public import C1484.SevenClasses

/-!
The reverse construction for the census. A balanced signed vector of
mass twelve gives a multiset of twelve triples, one sign per coordinate.
-/
@[expose] public section
open Finset
namespace C1484.Seven

def coord (z : Weights) : Fin 10 → ℤ := ![z.a,z.b,z.c,z.d,z.e,z.f,z.g,z.h,z.i,z.j]

theorem mass_sum (z : Weights) : (∑ k, (coord z k).natAbs) = mass z := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero,mass,Nat.add_assoc]
  rfl

theorem balanced_expand (a b c e f : ℤ) : balanced (expand a b c e f) := by
  simp only [balanced,expand]
  omega

def charge (z : Weights) (r : Index) (k : Fin 10) :=
  if r ∈ pos k then coord z k else -coord z k

set_option maxHeartbeats 600000 in
theorem zero_charge {z : Weights} (bal : balanced z) (r : Index) :
    (∑ k, charge z r k) = 0 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  unfold balanced at bal
  have cases6 : ∀ i : Index, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases cases6 r with rfl|rfl|rfl|rfl|rfl|rfl
  · change z.a + (z.b + (z.c + (z.d + (z.e + (z.f + (z.g + (z.h + (z.i + (z.j))))))))) = 0
    omega
  · change z.a + (z.b + (z.c + (z.d + (-z.e + (-z.f + (-z.g + (-z.h + (-z.i + (-z.j))))))))) = 0
    omega
  · change z.a + (-z.b + (-z.c + (-z.d + (z.e + (z.f + (z.g + (-z.h + (-z.i + (-z.j))))))))) = 0
    omega
  · change -z.a + (z.b + (-z.c + (-z.d + (z.e + (-z.f + (-z.g + (z.h + (z.i + (-z.j))))))))) = 0
    omega
  · change -z.a + (-z.b + (z.c + (-z.d + (-z.e + (z.f + (-z.g + (z.h + (-z.i + (z.j))))))))) = 0
    omega
  · change -z.a + (-z.b + (-z.c + (z.d + (-z.e + (-z.f + (z.g + (-z.h + (z.i + (z.j))))))))) = 0
    omega

def pick (z : Weights) (k : Fin 10) := if 0 ≤ coord z k then pos k else neg k

theorem pick_size (z : Weights) (k : Fin 10) : (pick z k).card = 3 := by
  have h : ∀ i, (pos i).card = 3 ∧ (neg i).card = 3 := by decide +kernel
  unfold pick
  split
  · exact (h k).1
  · exact (h k).2

theorem pick_pair (z : Weights) (k l : Fin 10) : ∃ r, r ∈ pick z k ∧ r ∈ pick z l := by
  have cert : ∀ i j : Fin 10,
      (∃ r, r ∈ pos i ∧ r ∈ pos j) ∧ (∃ r, r ∈ neg i ∧ r ∈ neg j) ∧
      (i ≠ j → ∃ r, r ∈ pos i ∧ r ∈ neg j) := by decide +kernel
  unfold pick
  split <;> split
  · exact (cert k l).1
  · exact (cert k l).2.2 (by rintro rfl; omega)
  · obtain ⟨r,hl,hk⟩ := (cert l k).2.2 (by rintro rfl; omega)
    exact ⟨r,hk,hl⟩
  · exact (cert k l).2.1

theorem row_charge (z : Weights) (r : Index) (k : Fin 10) :
    2 * ((↑((coord z k).natAbs * (if r ∈ pick z k then 1 else 0)) : ℤ)) =
      (coord z k).natAbs + charge z r k := by
  by_cases s : 0 ≤ coord z k <;> by_cases hr : r ∈ pos k <;>
    simp [pick,s,charge,neg,hr] <;> omega

abbrev Copies (z : Weights) := Σ k : Fin 10, Fin (coord z k).natAbs

theorem distribute {z : Weights} (sz : mass z = 12) :
    ∃ X : Array6, (∀ i, ∃ k, X i = pick z k) ∧ ∀ f : Support → ℕ,
      (∑ i, f (X i)) = ∑ k, (coord z k).natAbs * f (pick z k) := by
  have cn : Fintype.card Vertex = Fintype.card (Copies z) := by
    simp only [Copies,Fintype.card_sigma,Fintype.card_fin,mass_sum,sz]
  let g := Fintype.equivOfCardEq cn
  refine ⟨fun i => pick z (g i).1, fun i => ⟨_,rfl⟩,?_⟩
  intro f
  calc
    _ = ∑ t : Copies z, f (pick z t.1) := Fintype.sum_equiv g _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.sum_sigma]; simp

theorem realize {z : Weights} (bal : balanced z) (sz : mass z = 12) :
    ∃ X : Array6, Common X ∧ weights X = z := by
  obtain ⟨X,supp,dist⟩ := distribute sz
  refine ⟨X,⟨?_,?_,?_⟩,?_⟩
  · intro i
    obtain ⟨k,hk⟩ := supp i
    rw [hk,pick_size]
  · intro r
    have s := sum_congr (s₁:=univ) rfl (fun k _ => row_charge z r k)
    rw [← mul_sum,← Nat.cast_sum,← dist (fun t => if r ∈ t then 1 else 0),
      ← sum_filter,← card_eq_sum_ones,sum_add_distrib,← Nat.cast_sum,
      mass_sum,sz,zero_charge bal] at s
    omega
  · intro i j
    obtain ⟨k,hk⟩ := supp i
    obtain ⟨l,hl⟩ := supp j
    rw [hk,hl]
    exact pick_pair z k l
  · have sep : ∀ i j, pos i ≠ neg j := by decide +kernel
    have hits (s : Support) : freq X s =
        ∑ k, (coord z k).natAbs * (if pick z k = s then 1 else 0) := by
      rw [← dist (fun t => if t = s then 1 else 0),← sum_filter,← card_eq_sum_ones]
      rfl
    have eq (i : Fin 10) : weight X i = coord z i := by
      have p : freq X (pos i) = (coord z i).natAbs * (if pick z i = pos i then 1 else 0) := by
        rw [hits]
        refine Fintype.sum_eq_single i ?_
        intro j ne
        have diff : pick z j ≠ pos i := by
          unfold pick
          split
          · exact fun e => ne (pos_inj e)
          · exact Ne.symm (sep i j)
        simp [diff]
      have n : freq X (neg i) = (coord z i).natAbs * (if pick z i = neg i then 1 else 0) := by
        rw [hits]
        refine Fintype.sum_eq_single i ?_
        intro j ne
        have diff : pick z j ≠ neg i := by
          unfold pick
          split
          · exact sep j i
          · exact fun e => ne (neg_inj e)
        simp [diff]
      rw [weight,p,n]
      by_cases hi : 0 ≤ coord z i <;> simp [pick,hi,sep i i,Ne.symm (sep i i)] <;> omega
    simp only [weights,eq]
    rfl

end C1484.Seven
