module
public import LeapsInBounds.Proofs.CoveringDesignTen.Relabel

/-! Give combinatorial meanings to the small tables of incidence bits. -/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignTen
open Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 80000000
set_option Elab.async false

def outside : Finset P := univ.erase 8
def quad (i : Nat) := pts (get quads i)
def large (i : Nat) := pts (get big i)
def edge (j : Nat) := pts (get edges j)
def tri (j : Nat) := pts (get triangles j)

theorem all_quad : ∀ a ∈ outside.powersetCard 4, ∃ i : Fin 70, quad i.val = a := by decide +kernel
theorem all_large : ∀ a ∈ outside.powersetCard 5, ∃ i : Fin 56, large i.val = a := by decide +kernel

theorem edge_ok : ∀ j : Fin 19, edge j.val ⊆ outside ∧ (edge j.val).card = 2 ∧
    (∀ b ∈ fixed, ¬edge j.val ⊆ pts b) := by decide +kernel
theorem pair_ok : ∀ j : Fin 19, ∀ i : Fin 70,
    edge j.val ⊆ quad i.val → On (get single j.val) i.val := by decide +kernel

theorem tri_ok : ∀ j : Fin 56, On initial j.val →
    tri j.val ⊆ outside ∧ (tri j.val).card = 3 ∧ (∀ b ∈ fixed, ¬tri j.val ⊆ pts b) := by decide +kernel
theorem quad_ok : ∀ j : Fin 56, ∀ i : Fin 70,
    On (get trio i.val) j.val → ¬tri j.val ⊆ quad i.val := by decide +kernel
theorem large_ok : ∀ j : Fin 56, ∀ i : Fin 56,
    tri j.val ⊆ large i.val → On (get columns j.val) i.val := by decide +kernel
theorem seed_ok : ∀ z : Fin 17, ∀ j : Fin 56, On (get seeds z.val) j.val →
    On initial j.val ∧ ∀ q ∈ get standard z.val, ¬tri j.val ⊆ pts q := by decide +kernel

theorem standard_ok : ∀ z : Fin 17, ∀ q ∈ get standard z.val, (8 : P) ∉ pts q := by decide +kernel

theorem below {r : Nat} (i : Nat) (hi : i ∈ unpack r) : i < 70 := by
  simp only [unpack,first,second,third,fourth,fifth,List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

theorem from_demand {r j i : Nat} (h : On (demand r) j) (hi : i ∈ unpack r) :
    On (get trio i) j := by
  simp only [unpack,List.mem_cons,List.not_mem_nil,or_false] at hi
  simp only [On,demand,Nat.testBit_and,Bool.and_eq_true] at h
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

end LeapsInBounds.Proofs.CoveringDesignTen
