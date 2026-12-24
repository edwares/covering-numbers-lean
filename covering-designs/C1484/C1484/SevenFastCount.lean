module

public import C1484.SevenFastHigh

/-! The six-bit ripple-carry adder and four-bit sorting network. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

private theorem carry_eq (j a b c : ℕ) :
    bit j (a ^^^ b ^^^ c) + 2 * bit j (carry a b c) = bit j a + bit j b + bit j c := by
  simp only [carry,bit,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit j <;> cases b.testBit j <;> cases c.testBit j <;> decide

theorem plusBits_eq {s t : Acc} {j : ℕ} (lt : amount j s + amount j t < 64) :
    amount j (plusBits s t) = amount j s + amount j t := by
  let u := s.1
  let v := t.1
  let b := u.a &&& v.a
  let c := carry u.b v.b b
  let d := carry u.c v.c c
  let e := carry u.d v.d d
  let f := carry u.e v.e e
  have h1 := bit_add j u.a v.a
  have h2 := carry_eq j u.b v.b b
  have h3 := carry_eq j u.c v.c c
  have h4 := carry_eq j u.d v.d d
  have h5 := carry_eq j u.e v.e e
  have h6 := carry_eq j s.2 t.2 f
  simp only [amount,plusBits,value] at lt ⊢
  dsimp only [f,e,d,c,b,u,v] at h1 h2 h3 h4 h5 h6
  omega

theorem sortedBits_iff (j a b c d : ℕ) :
    let h := sortedBits a b c d
    let n := bit j a + bit j b + bit j c + bit j d
    (h.one.testBit j = true ↔ 1 ≤ n) ∧ (h.two.testBit j = true ↔ 2 ≤ n) ∧
    (h.three.testBit j = true ↔ 3 ≤ n) ∧ (h.four.testBit j = true ↔ 4 ≤ n) := by
  simp only [sortedBits,bit,Nat.testBit_or,Nat.testBit_and]
  cases a.testBit j <;> cases b.testBit j <;> cases c.testBit j <;>
    cases d.testBit j <;> decide

variable {A : Array6} {X : Side} {C : Codes} {j : ℕ} {P : Finset Point}
    {v i : Point} {r s t u : Fin 7}

theorem rowCount_eq (ok : Agrees P (read C j) X) (r : Fin 7) :
    amount j (rowCount P C r) = (partialRow X P r).card := by
  rw [rowCount,card_acc (by decide)]
  congr 1
  ext i
  simp only [partialRow,mem_filter]
  exact and_congr_right fun hi => agree_at ok hi r

theorem cost4_eq (h : Admissible A X) (ok : Agrees P (read C j) X)
    (four : members (X v) = [r,s,t,u]) :
    amount j (cost4 P C r s t u) = ∑ k ∈ P, (X v ∩ X k).card := by
  have eq : (∑ k ∈ P, (X v ∩ X k).card) =
      ∑ w ∈ X v, (partialRow X P w).card := by
    have pair (k : Point) : X v ∩ X k = (X v).filter fun w => w ∈ X k := by ext; simp
    simp_rw [pair,partialRow,card_filter]
    rw [sum_comm]
  rw [eq,← member_sum,four]
  have b (w : Fin 7) : amount j (rowCount P C w) ≤ 7 := by
    rw [rowCount_eq ok]
    exact (capacity_of_agrees h.1 (X:=X) (P:=P) (fun _ _ => rfl) w).1
  have rs := plusBits_eq (s:=rowCount P C r) (t:=rowCount P C s) (j:=j)
    (by have := b r; have := b s; omega)
  have tu := plusBits_eq (s:=rowCount P C t) (t:=rowCount P C u) (j:=j)
    (by have := b t; have := b u; omega)
  have br := b r
  have bs := b s
  have bt := b t
  have bu := b u
  simp only [cost4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [plusBits_eq (by omega),rs,tu]
  simp [rowCount_eq ok,Nat.add_assoc]

theorem shared_size (ok : Agrees P (read C j) X) (hi : i ∈ P)
    (four : members (X v) = [r,s,t,u]) :
    bit j (C i r) + bit j (C i s) + bit j (C i t) + bit j (C i u) = (X i ∩ X v).card := by
  rw [← one_sum ok hi, four]
  simp [Nat.add_assoc]

end C1484.Seven.Packed
