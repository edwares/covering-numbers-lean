module
public import LeapsInBounds.Proofs.CoveringDesignTen.Enumeration

/-!
A leaf records a permutation of the nine remaining points to one of
17 explicit links. Check that the permutation is onto and sends every
row into that link. It may send the marked partner to a different point.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignTen
open Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 80000000
set_option Elab.async false

abbrev P := Fin 9
def pts (a : Nat) : Finset P := univ.filter (fun i => On a i.val)
@[simp] theorem mem_pts {a : Nat} {i : P} : i ∈ pts a ↔ On a i.val := by simp [pts]
def fixed : List Nat := [263,281,480]
def link (q : List Nat) := fixed ++ q
def layout (r : Nat) := link ((unpack r).map (get quads))
def shape (r : Nat) := link (get standard (number r))

def turn (p : Nat) (i : P) : P := ⟨(p >>> (4*i.val)) % 16 % 9, by omega⟩
def points : List P := [0,1,2,3,4,5,6,7,8]
def place (p a : Nat) :=
  flags (fun i => (turn p i).val) (points.filter fun i => a.testBit i.val)
def valid (r : Nat) :=
  flags (fun i => (turn (perm r) i).val) points == 511 &&
    (layout r).all (fun a => (shape r).contains (place (perm r) a))

theorem perms_checked : records.all valid = true := by decide +kernel

theorem has_point (i : P) : i ∈ points := by revert i; decide

theorem flag_of_mem {α : Type} {l : List α} {f : α → Nat} {a : α} (h : a ∈ l) :
    On (flags f l) (f a) := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    simp only [On,flags,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
    rcases List.mem_cons.mp h with rfl|hh
    · left; rfl
    · right; exact ih hh

theorem relabel {r : Nat} (hr : r ∈ records) :
    ∃ e : P ≃ P, ∀ a ∈ layout r, ∃ b ∈ shape r, ∀ i : P, i ∈ pts a ↔ e i ∈ pts b := by
  have h := List.all_eq_true.mp perms_checked r hr
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at h
  have sur : Function.Surjective (turn (perm r)) := by
    intro j
    have hj : On 511 j.val := by
      change On (2^9-1) j.val
      rw [On,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact j.isLt
    rw [← h.1] at hj
    obtain ⟨i,_,eq⟩ := has_flag hj
    exact ⟨i,Fin.ext eq⟩
  have bij := (Fintype.bijective_iff_surjective_and_card _).mpr ⟨sur,rfl⟩
  refine ⟨Equiv.ofBijective _ bij,?_⟩
  intro a ha
  refine ⟨_,h.2 a ha,fun i => ?_⟩
  rw [mem_pts,mem_pts]
  change On a i.val ↔ On (place (perm r) a) (turn (perm r) i).val
  constructor
  · intro hh
    exact flag_of_mem (f := fun i => (turn (perm r) i).val)
      (List.mem_filter.mpr ⟨has_point i,hh⟩)
  · intro hh
    obtain ⟨z,hz,he⟩ := has_flag hh
    have : z = i := bij.injective (Fin.ext he)
    subst z
    exact (List.mem_filter.mp hz).2

end LeapsInBounds.Proofs.CoveringDesignTen
